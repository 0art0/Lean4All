(** * The source block read through τ (milestone G6b, S1)

    For a block whose container occurrences capture earlier fields, the
    source inductive is interpreted by the τ-image of its compiled target
    ([nested_tau_step]).  This file proves that this interpretation is the
    constructor semantics of the source declaration:

    - [tau_img_small]: the τ-image family is small (replacement along the
      functional relation τ);
    - the key arguments of a compiled copy fit the container parameters;
    - a container occurrence with captures denotes the τ-image of its copy;
    - every source constructor corresponds to its compiled constructor.

    No axiom, no admitted statement. *)
(* run 229: libraries required by the merged module NestedMvpXOracleP below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Require MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Require MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpConv.
Require MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpInferP MetaRocq.SetModel.Nested.NestedMvpXOracle.
Module NestedMvpXOracleP.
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
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.Syntax.PCUICInduction MetaRocq.PCUIC.Syntax.PCUICLiftSubst MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec.
Import MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses.
Import MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.NestedMvpConv.
Import MetaRocq.SetModel.Nested.NestedMvpCvLead MetaRocq.SetModel.Nested.NestedMvpInferP MetaRocq.SetModel.Nested.NestedMvpXOracle.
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
End NestedMvpXOracleP.
Import NestedMvpXOracleP.

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets.
From MetaRocq.SetModel Require Import NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpTarget NestedMvpInferX.
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICWeakeningTyp.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts PCUICWeakeningEnv.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require PCUICStructuralGuardCorrect.
From MetaRocq.SetModel Require Import NestedMvpXOracle NestedMvpBetaX.
Import MetaRocq.SetModel.Nested.NestedMvpBetaX.NestedMvpXOracleTyp.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBodyCheck.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedNewInd ModelNestedTau ModelNestedTauCorr.
From MetaRocq.SetModel Require Import NestedMvpArgsMt.
Import MetaRocq.SetModel.Nested.NestedMvpBetaChain.

Set Default Goal Selector "!".

Module ModelNestedTauSource (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCorr.ModelNestedTauCorr Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.

Module TauSource.

(** ** The τ-image family is small *)
Section Small.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : iblock_shape md sel)
 (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (caps : nat -> nat) (nopi : tau_nopib kn md sel = true) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)).

Theorem tau_img_small As Is b body : #|As| = md.(ind_npars) -> sel b = true ->
 nth_error md.(ind_bodies) b = Some body ->
 pars_fit g md (subst_instance_valuation u v) As ->
 tau_img g kn md sel caps u v As b Is ∈ 𝕍 (lvl (subst_instance_valuation u v) body.(ind_sort)).
Proof.
 intros length selected eb fit.
 set (n := lvl (subst_instance_valuation u v) body.(ind_sort)).
 set (X := iblock_original g kn b u v As Is).
 set (f := fun x => { y ϵ 𝕍 n ∣ tau_rel g kn md sel caps u v As (b, (Is, (x, y))) }).
 assert (di : declared_inductive Σ (mkInd kn b) md body) by (split; [exact declared|exact eb]).
 assert (e : tau_img g kn md sel caps u v As b Is ≡ ⋃ (repl X f)).
 { apply ZFext; intros y hy.
   - destruct (fstS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed heq0
                      As Is b y length selected) hy) as [x [hx r]].
     apply (sndS (ZFinunion _ _)). exists (f x). split; [apply (sndS (in_repl _ _ _)); exists x; split; [exact hx|reflexivity]|].
     apply ZFincomp. split; [|exact r].
     unfold tau_img in hy. rw eb in hy. apply ZFincomp in hy. exact (fstS hy).
   - destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     have ys' := transpS (fun s => y ∈ s) es ys. apply ZFincomp in ys'.
     apply (sndS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed heq0
                    As Is b y length selected)).
     exists x. split; [exact hx|exact (sndS ys')]. }
 apply (transpS (fun S => S ∈ 𝕍 n) (sym e)).
 destruct body.(ind_ctors) as [|c0 cs0] eqn:ctors.
 - assert (empty : ⋃ (repl X f) ≡ ∅).
   { apply ZFext; intros y hy; [|destruct (ZFinempty _ hy)].
     destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     destruct (rm_noctors _ _ modeled (mkInd kn b) md body u v (As ++ Is) x di ctors hx) as [ff]. destruct ff. }
   apply (transpS (fun S => S ∈ 𝕍 n) (sym empty)). apply empty_in_univ.
 - assert (inf : ind_informative body) by (left; rw ctors; discriminate).
   assert (fit' : pars_fit g md (subst_instance_valuation u v) (As ++ Is)).
   { unfold pars_fit in *. rw length_app -length. 
     replace (#|As| <=? #|As| + #|Is|) with true by (symmetry; apply Nat.leb_le; lia).
     split; [exact ttS|]. rw firstn_app_len. destruct fit as [_ fit]. rw firstn_all2 in fit; [lia|]. exact fit. }
   pose proof (GR.realized_completed_family_small Σ g modeled φ (mkInd kn b) md body u v (As ++ Is) di inf
     (proj1 (ibs_bodies _ _ shape b body eb)) instance valid
     (instance_valuation_satisfies Σ Σ0 φ md.(ind_universes) u v wellformed heq0
        (rm_udecl _ _ modeled kn md declared) instance valid) fit') as small.
   apply union_in_univ.
   + apply repl_in_univ; [exact small|]. intros x hx.
     have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
     have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
     destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
     have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
     assert (es : f x ≡ setSingl y0).
     { apply ZFext; intros y hy.
       - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
         apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
       - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
           (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                    exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). apply ZFuniv_pair; exact y0n.
   + intros s hs. destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es)).
     have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
     have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
     destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
     have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
     assert (es' : f x ≡ setSingl y0).
     { apply ZFext; intros y hy.
       - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
         apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
       - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
           (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                    exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
     apply (transpS (fun S => S ∈ 𝕍 n) (sym es')). apply ZFuniv_pair; exact y0n.
Qed.

(** The same at any level bounding the original family (a recursive field of
    another body of the block lives at that body's level). *)
Lemma tau_img_small_at n As Is b : #|As| = md.(ind_npars) -> sel b = true ->
 pars_fit g md (subst_instance_valuation u v) As ->
 iblock_original g kn b u v As Is ∈ 𝕍 n ->
 tau_img g kn md sel caps u v As b Is ∈ 𝕍 n.
Proof.
 intros length selected fit small.
 set (X := iblock_original g kn b u v As Is) in *.
 set (f := fun x => { y ϵ 𝕍 n ∣ tau_rel g kn md sel caps u v As (b, (Is, (x, y))) }).
 assert (e : tau_img g kn md sel caps u v As b Is ≡ ⋃ (repl X f)).
 { apply ZFext; intros y hy.
   - destruct (fstS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed heq0
                      As Is b y length selected) hy) as [x [hx r]].
     apply (sndS (ZFinunion _ _)). exists (f x). split; [apply (sndS (in_repl _ _ _)); exists x; split; [exact hx|reflexivity]|].
     apply ZFincomp. split; [|exact r].
     exact (tau_rank g kn md sel caps u v As n nopi _ r (ZFuniv_trans _ _ _ hx small)).
   - destruct (fstS (ZFinunion _ _) hy) as [s [hs ys]].
     destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
     have ys' := transpS (fun s => y ∈ s) es ys. apply ZFincomp in ys'.
     apply (sndS (tau_img_spec Σ g modeled kn md sel shape declared φ u instance v valid caps nopi wellformed heq0
                    As Is b y length selected)).
     exists x. split; [exact hx|exact (sndS ys')]. }
 apply (transpS (fun S => S ∈ 𝕍 n) (sym e)).
 assert (fx : forall x, x ∈ X -> f x ∈ 𝕍 n).
 { intros x hx.
   have hxn : x ∈ 𝕍 n := ZFuniv_trans _ _ _ hx small.
   have lp := fstS (iblock_fixed_point Σ g modeled kn md sel shape declared φ u instance v valid As Is b x length fit selected) hx.
   destruct (tau_total g kn md sel caps u v As nopi (b, (Is, x)) lp) as [y0 r0]. cbn in r0.
   have y0n : y0 ∈ 𝕍 n := tau_rank g kn md sel caps u v As n nopi _ r0 hxn.
   assert (es : f x ≡ setSingl y0).
   { apply ZFext; intros y hy.
     - apply ZFincomp in hy. have ey := tau_functional g kn md sel caps u v As _ r0 y (sndS hy). cbn in ey.
       apply (sndS (ZFinpairing _ _ _)). left. exact (sym ey).
     - destruct (fstS (ZFinpairing _ _ _) hy) as [ey|ey]; apply ZFincomp;
         (split; [exact (transpS (fun z => z ∈ 𝕍 n) (sym ey) y0n)|
                  exact (transpS (fun z => tau_rel g kn md sel caps u v As (b, (Is, (x, z)))) (sym ey) r0)]). }
   apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). apply ZFuniv_pair; exact y0n. }
 apply union_in_univ.
 + apply repl_in_univ; [exact small|exact fx].
 + intros s hs. destruct (fstS (in_repl _ _ _) hs) as [x [hx es]].
   apply (transpS (fun S => S ∈ 𝕍 n) (sym es)). exact (fx x hx).
Qed.
End Small.

(** Run 18 (M3b): a telescope satisfied at [subst_instance_valuation u v]
    by universe-closed assumptions is a context satisfied at [v]. *)
Lemma tau_tsat_sat_ctx_g (g : genv) (hg : genv_ok g) u v Δ E bs :
  Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) Δ ->
  tsat g (subst_instance_valuation u v) (List.rev Δ) junk bs ->
  (forall i, E i ≡ tenv g (subst_instance_valuation u v) (List.rev Δ) junk bs i) -> sat_ctx g v E Δ.
Proof.
 intros hf hts e. have sa := tsat_sat_ass g _ Δ junk bs hts.
 have sa' := sat_ass_ext g _ Δ _ _ (fun i => sym (e i)) sa. clear sa e hts.
 revert E sa'. induction hf as [|d Δ [hb hcu] _ IH]; intros E sa; cbn; [exact ttS|].
 destruct d as [na [b|] ty]; cbn in hb, hcu, sa |- *; [discriminate|].
 destruct sa as [s1 s2]. refine (mkAndS (IH _ s1) (mkAndS _ ttS)).
 have e := interp_subst_instance g v u ty (fun n => E (S n)) hg.
 rw (PCUICUnivSubst.closedu_subst_instance u ty hcu) in e.
 exact (transpS (fun Y => _ ∈ Y) (sym e) s2).
Qed.

(** ** The key arguments of a copy fit the container parameters *)
Section KeyFit.
Context {cf : checker_flags} (Σ : global_env) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes)) (gt : genv) (hgt : genv_ok gt)
 (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
 (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT)
 (modeled : realized_env_model Σ gt) (declared : declared_minductive Σ tg mt)
 φ ut (instance : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (m : nat) (capTs : list term) (Bs cs : list ZFSet)
 (capTs_length : #|capTs| = m) (cs_length : #|cs| = m) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit gt mt (subst_instance_valuation ut v) Bs)
 (capTs_free : forallb (tau_free tg 0) capTs = true)
 (cs_fit : forall p B, nth_error capTs p = Some B ->
   nth p cs ∅ ∈ interp gt (subst_instance_valuation ut v) junk B)
 (ue : option LevelSet.t) (hue : mvp_ue_ok ue (global_ext_levels (Σ, φ))).
(* E2 stage 1b: the external inputs of the capture gate and the soundness of
   its lift oracle, for closed key arguments with lifts. *)
Context {orc : NestedMvpInfer.mvp_orc} {hup : NestedMvpInfer.mvp_up_sound (global_constraints Σ)}.
Let g' := tau_target_genv_at gt tg mt caps.
Let wt := subst_instance_valuation ut v.
Let Ecap := tau_cap_env gt mt v ut m Bs cs.
Let count := ibs_count _ _ sht.
Let pars := ibs_parameters _ _ sht.
Let ut_length := consistent_instance_length instance.

Definition tau_direct_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body, a = tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m) /\
  nth_error mt.(ind_bodies) j = Some body /\ subst_instance ui p.(decl_type) = tSort body.(ind_sort).
Definition tau_closed_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 (mvp_closed_arg_okb ue Σ.(declarations) ui a p = true \/ mvp_up_arg_okb ue Σ.(declarations) ui a p = true) /\
 tau_free tg 0 a = true.
Definition tau_lam_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists na na' sA j body A idx,
  a = tLambda na sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort))
        (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) (S m) ++ idx)) /\
  nth_error mt.(ind_bodies) j = Some body /\
  subst_instance ui p.(decl_type) = tProd na' sA (Sort.super body.(ind_sort)) A (tSort body.(ind_sort)) /\
  tau_free tg 0 A = true.
Definition tau_cap_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j B, a = tRel j /\ j < m /\ nth_error capTs (m - S j) = Some B /\ subst_instance ui p.(decl_type) = B.
(** G7b-1: a direct argument at index arguments (a fiber of the family). *)
Definition tau_idirect_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body idx, a = tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m ++ idx) /\
  nth_error mt.(ind_bodies) j = Some body /\ subst_instance ui p.(decl_type) = tSort body.(ind_sort).
(** G7c-3: a lambda telescope [fun (x1 : A1) .. (xn : An) => I_j params idx]
    at the parameter type [A1 -> .. -> An -> Type_b].  The remaining
    telescope of the parameter type is either the final sort or a closed,
    universe-free, checked product at a universe-closed sort. *)
Definition tau_tele_ok (T : term) (s : sort) : Prop :=
 (exists b, T = tSort b /\ s = Sort.super b) \/
 (closedu 0 T = true /\ closedu_sort 0 s = true /\ mvp_ufreeb ue T = true /\
  mvp_check (lookup_global Σ.(declarations)) mvp_mono_inst [] T (tSort s) = true) \/
 (* Run 43: a universe-closed telescope typed at a universe-closed sort
    (the telescope accepted by the conversion-aware inference) *)
 (closedu 0 T = true /\ closedu_sort 0 s = true /\ ∥ (Σ, φ) ;;; [] |- T : tSort s ∥).

Inductive tau_lamn : nat -> term -> term -> Prop :=
| tau_lamn_leaf q j body idx : nth_error mt.(ind_bodies) j = Some body ->
   tau_lamn q (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q ++ idx))
     (tSort body.(ind_sort))
| tau_lamn_lam q na na' sA sS A B t T' : tau_free tg 0 A = true -> Sort.is_propositional sS = false ->
   tau_tele_ok T' sS -> tau_lamn (S q) t T' ->
   tau_lamn q (tLambda na sA sS A B t) (tProd na' sA sS A T')
(* E2 stage 3 (K1): a lift of the body, accepted by the oracle, between universe-closed sorts *)
| tau_lamn_up q s1 s2 A : NestedMvpInfer.mvp_upb s1 s2 = true -> closedu_sort 0 s1 = true -> closedu_sort 0 s2 = true ->
   tau_lamn q A (tSort s1) -> tau_lamn q (tUp s1 s2 A) (tSort s2).

Definition tau_lamn_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 tau_lamn m a (subst_instance ui p.(decl_type)).

(** Gate gap (d2): a parameter variable of the block, at a parameter whose
    type is the (block-free, closed) type of the container parameter. *)
Definition tau_par_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists i d, a = tRel (m + i) /\ nth_error mt.(ind_params) i = Some d /\ d.(decl_body) = None /\
  d.(decl_type) = subst_instance ui p.(decl_type) /\ tau_free tg 0 d.(decl_type) = true.

(** Run 15 (K'): an opaque key argument [a0{0 := H}] for a direct
    reference [H] to an original body, with [a0] typed in the environment
    under the hole variable [x : Type_b]. *)
Definition tau_hole_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body a0,
  a = subst [tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m)] 0 a0 /\
  nth_error mt.(ind_bodies) j = Some body /\ closedu 0 a0 /\ closedu 0 (tSort body.(ind_sort)) /\
  tau_free tg 1 a0 = true /\
  ∥ (Σ, φ) ;;; [mvp_hole_decl body.(ind_sort)] |- a0 : lift0 1 (subst_instance ui p.(decl_type)) ∥.

(** Run 18 (M3b): an opaque key argument open in the block parameters and
    the captures: [a0] is typed under [params ,,, Γ1 ,, x : Type_b], where
    [Γ1] has the capture types, and [H] is the direct reference at the
    parameters. *)
Definition tau_hole_p_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists j body a0 Γ1 k,
  a = subst [tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m)] 0 a0 /\
  nth_error mt.(ind_bodies) j = Some body /\ closedu 0 a0 /\ closedu 0 (tSort body.(ind_sort)) /\
  tau_free tg k a0 = true /\
  closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
  #|Γ1| = m /\
  (forall i d, nth_error Γ1 i = Some d -> nth_error (List.rev capTs) i = Some d.(decl_type)) /\
  Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) (Γ1 ++ mt.(ind_params)) /\
  ∥ (Σ, φ) ;;; (mt.(ind_params) ,,, Γ1) ,, mvp_hole_decl body.(ind_sort) |- a0 : lift0 1 (subst_instance ui p.(decl_type)) ∥.

(** Run 21 (ruling 3): an open key argument without block occurrence,
    typed under [params ,,, Γ1] where [Γ1] has the capture types. *)
Definition tau_open_arg (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 exists Γ1 k,
  closedu 0 a /\ tau_free tg k a = true /\
  closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
  #|Γ1| = m /\
  (forall i d, nth_error Γ1 i = Some d -> nth_error (List.rev capTs) i = Some d.(decl_type)) /\
  Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) (Γ1 ++ mt.(ind_params)) /\
  ∥ (Σ, φ) ;;; mt.(ind_params) ,,, Γ1 |- a : subst_instance ui p.(decl_type) ∥.

(** The run 14 forms, kept under their own name. *)
Definition tau_arg_r14 (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 tau_direct_arg ui a p \/ tau_closed_arg ui a p \/ tau_lam_arg ui a p \/ tau_cap_arg ui a p \/
   tau_idirect_arg ui a p \/ tau_lamn_arg ui a p \/ tau_par_arg ui a p.

(** Run 18: with the parameter-open hole arm [tau_hole_p_arg]; run 21:
    with the open arm [tau_open_arg]. *)
Definition tau_arg_g (ui : Instance.t) (a : term) (p : context_decl) : Prop :=
 p.(decl_body) = None /\ (tau_arg_r14 ui a p \/ tau_hole_arg ui a p \/ tau_hole_p_arg ui a p \/ tau_open_arg ui a p).

Lemma tau_cap_env_pars i : Ecap (m + i) ≡ penv gt wt mt Bs i.
Proof.
 unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (m + i) m); [lia|].
 replace (m + i - m) with i by lia. reflexivity.
Qed.

Lemma tau_direct_small E q j body : (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 nth_error mt.(ind_bodies) j = Some body ->
 interp g' wt E (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q))
  ∈ interp_sort wt body.(ind_sort).
Proof.
 intros hE found.
 rw (interp_sort_relevant_lvl wt _ (proj1 (ibs_bodies _ _ sht j body found))).
 have e := tau_rec_interp gt hgt tg mt caps nopi count pars ut v ut_length Bs Bs_length q E j [] hE.
 rw app_nil_r in e.
 refine (transpS (fun X => X ∈ _) (sym e) _).
 exact (tau_img_small Σ gt modeled tg mt xpredT sht declared φ ut instance v valid caps nopi wellformed heq0
          Bs [] j body Bs_length eq_refl found Bs_fit).
Qed.

(** G7b-1: the same at arbitrary index arguments: the copy reads the fiber
    of the image family at the interpreted indices, which is small. *)
Lemma tau_idirect_small E q j body idx : (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 nth_error mt.(ind_bodies) j = Some body ->
 interp g' wt E (tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) q ++ idx))
  ∈ interp_sort wt body.(ind_sort).
Proof.
 intros hE found.
 rw (interp_sort_relevant_lvl wt _ (proj1 (ibs_bodies _ _ sht j body found))).
 have e := tau_rec_interp gt hgt tg mt caps nopi count pars ut v ut_length Bs Bs_length q E j idx hE.
 refine (transpS (fun X => X ∈ _) (sym e) _).
 exact (tau_img_small Σ gt modeled tg mt xpredT sht declared φ ut instance v valid caps nopi wellformed heq0
          Bs (map (interp g' wt E) idx) j body Bs_length eq_refl found Bs_fit).
Qed.

(** G7c-3: the remaining telescope of a parameter type is small at its sort. *)
Lemma tau_tele_sorted T s γ : tau_tele_ok T s -> interp gt wt γ T ∈ interp_sort wt s.
Proof.
 intros [(b & -> & ->)|h].
 - cbn [interp]. unfold interp_sort. rw to_csort_super.
   destruct (Sort.to_csort _ b); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
 - have h3 : closedu 0 T = true /\ closedu_sort 0 s = true /\ ∥ (Σ, φ) ;;; [] |- T : tSort s ∥.
   { destruct h as [(hcu & hcs & hfree & hck)|h]; [|exact h]. split; [exact hcu|split; [exact hcs|]]. constructor.
     exact (mvp_check_sound _ _ (Σ, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] T _ hck localenv_nil (mvp_ufreeb_wf _ ue T hue hfree)). }
   destruct h3 as (hcu & hcs & ht). destruct ht as [ht].
   destruct ((realized_sound_in Σ gt φ Σ0 modeled wellformed heq0).1 [] T _ ht) as [hw hb].
   destruct hb as [hm _].
   have mm := hm v γ valid ttS.
   have e1 := interp_subst_instance gt v ut T γ (rm_ok _ _ modeled).
   rw (PCUICUnivSubst.closedu_subst_instance ut T hcu) in e1.
   have e2 := interp_subst_instance gt v ut (tSort s) γ (rm_ok _ _ modeled).
   rw (PCUICUnivSubst.closedu_subst_instance ut (tSort s) hcs) in e2.
   exact (transp2S (fun X Y => X ∈ Y) e1 e2 mm).
Qed.

Lemma tau_lamn_mem q a T : tau_lamn q a T -> forall E γ, (forall i, E (q + i) ≡ penv gt wt mt Bs i) ->
 interp g' wt E a ∈ interp gt wt γ T.
Proof.
 induction 1 as [q j body idx found|q na na' sA sS A B t T' hfree hsp htele _ IH|q s1 s2 A hu hc1 hc2 _ IH]; intros E γ hE.
 3:{ (* the lift is transparent; the universe grows *)
     cbn [interp]. have mm := IH E γ hE.
     have e1 := interp_subst_instance gt v ut (tSort s1) γ (rm_ok _ _ modeled).
     rw (PCUICUnivSubst.closedu_subst_instance ut (tSort s1) hc1) in e1.
     have e2 := interp_subst_instance gt v ut (tSort s2) γ (rm_ok _ _ modeled).
     rw (PCUICUnivSubst.closedu_subst_instance ut (tSort s2) hc2) in e2.
     refine (transpS (fun X => _ ∈ X) e2 _).
     have mm' := transpS (fun X => _ ∈ X) (sym e1) mm.
     exact (interp_sort_leq _ v s1 s2 _ valid (NestedMvpInfer.mvp_up_sound_ext (Σ, φ) hup _ _ hu) mm'). }
 - exact (tau_idirect_small E q j body idx hE found).
 - cbn [interp]. rw hsp.
   assert (eA : interp g' wt E A ≡ interp gt wt γ A).
   { refine (trans (tau_free_interp gt tg mt caps ut v 0 A E hfree) _).
     exact (interp_closed gt wt 0 A E γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)). }
   refine (transpS (fun X => lam X _ ∈ setPi _ (interp gt wt γ A) _) (sym eA) _).
   apply lam_in_pi.
   + intros x _. apply lvl_product_cod; [exact hsp|]. exact (tau_tele_sorted T' sS _ htele).
   + intros x _. apply IH. intros i. exact (hE i).
Qed.

Lemma tau_arg_r14_mem ui (cu : closedu_instance 0 ui) a p γ : tau_arg_r14 ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros [h|[h|[h|[h|[h|[h|h]]]]]].
 7:{ (* gate gap (d2): a parameter variable of the block *)
     destruct h as (i & d & -> & hd & hb & hty & hfree).
     refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
     rw -hty. cbn [interp].
     refine (transpS (fun y => y ∈ _) (sym (tau_cap_env_pars i)) _).
     unfold penv.
     assert (hts : tsat gt wt (ptel mt) junk Bs).
     { pose proof Bs_fit as fit0. destruct fit0 as [_ fit].
       rw firstn_all2 in fit; [lia|]. exact fit. }
     have hlt := nth_error_Some_length hd.
     assert (hq : nth_error (ptel mt) (#|mt.(ind_params)| - S i) = Some d).
     { unfold ptel. rw -nth_error_rev; [exact hlt|exact hd]. }
     have hmem := tsat_nth _ _ _ _ _ _ _ hts hq hb.
     have el : #|ptel mt| - S (#|mt.(ind_params)| - S i) = i by (unfold ptel; rw List.length_rev; lia).
     rw el in hmem.
     refine (transpS (fun X => _ ∈ X) (interp_closed gt wt 0 _ _ γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)) hmem). }
 6:{ refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
     exact (tau_lamn_mem m a _ h Ecap γ tau_cap_env_pars). }
 - destruct h as (j & body & -> & found & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty. exact (tau_direct_small Ecap m j body tau_cap_env_pars found).
 - destruct h as [hc hfree].
   refine (transpS (fun X => X ∈ _) (sym (tau_free_interp gt tg mt caps ut v 0 a Ecap hfree)) _).
   destruct hc as [hc|hc].
   + exact (GR.mvp_closed_arg_mem Σ wellformed heq0 gt modeled φ ut v valid ue hue ui a p Ecap γ hc).
   + (* E2 stage 1b: a closed key argument with lifts *)
     destruct (mvp_up_arg_okb_inv _ _ _ _ _ hc) as (L & eL & hcu & hlv & hca & hcT & hck).
     have hL : LevelSet.Subset L (global_ext_levels (Σ, φ)).
     { have h := hue. rw eL in h. exact h. }
     have ht : (Σ, φ) ;;; [] |- a : subst_instance ui p.(decl_type).
     { exact (NestedMvpInfer.mvp_check_up_sound (Σ, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil). }
     exact (GR.mvp_typed_arg_mem Σ wellformed heq0 gt modeled φ ut v valid ui a p Ecap γ hcu ht).
 - destruct h as (na & na' & sA & j & body & A & idx & -> & found & hty & hfree).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty.
   have hsp : Sort.is_propositional (Sort.super body.(ind_sort)) = false by destruct (ind_sort body).
   cbn [interp]. rw hsp.
   assert (eA : interp g' wt Ecap A ≡ interp gt wt γ A).
   { refine (trans (tau_free_interp gt tg mt caps ut v 0 A Ecap hfree) _).
     exact (interp_closed gt wt 0 A Ecap γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)). }
   refine (transpS (fun X => lam X _ ∈ setPi _ (interp gt wt γ A) _) (sym eA) _).
   apply lam_in_pi.
   + intros _ _. apply lvl_product_cod; [exact hsp|]. unfold interp_sort. rw to_csort_super.
     destruct (Sort.to_csort _ (ind_sort body)); [apply prop_in_univ|apply prop_in_univ|apply ZFuniv_hierarchy].
   + intros x _.
     refine (tau_idirect_small (scons x Ecap) (S m) j body idx _ found).
     intros i. exact (tau_cap_env_pars i).
 - destruct h as (j & B & -> & hj & hB & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty.
   have hfree : tau_free tg 0 B = true := proj1 (forallb_forall _ _) capTs_free B (nth_error_In _ _ hB).
   refine (transpS (fun X => _ ∈ X) (interp_closed gt wt 0 B junk γ _ hfree (fun n hn => match Nat.nlt_0_r n hn with end)) _).
   cbn [interp]. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec j m) as [_|]; [|lia].
   rw rev_nth; [lia|]. rw cs_length. exact (cs_fit _ _ hB).
 - destruct h as (j & body & idx & -> & found & hty).
   refine (transpS (fun X => _ ∈ X) (interp_closedu_instance gt ui ut v γ _ (rm_ok _ _ modeled) cu) _).
   rw hty. exact (tau_idirect_small Ecap m j body idx tau_cap_env_pars found).
Qed.

(** Run 15 (K'): membership of an opaque key argument: substitute the
    denotation of the direct reference (a small set, [tau_direct_small])
    for the hole, then read the typing of [a0] under the hole. *)
Lemma tau_hole_mem ui a p γ : tau_hole_arg ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros (j & body & a0 & -> & found & cu & cuS & hfree & [ht]).
 set (H := tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m)).
 have hX := tau_direct_small Ecap m j body tau_cap_env_pars found. fold H in hX.
 set (X := interp g' wt Ecap H) in hX.
 destruct ((realized_sound_in Σ gt φ Σ0 modeled wellformed heq0).1 _ a0 _ ht) as [hw hb].
 destruct hb as [hm _].
 assert (eS : interp gt v γ (tSort body.(ind_sort)) ≡ interp gt wt γ (tSort body.(ind_sort))).
 { have e := interp_subst_instance gt v ut (tSort body.(ind_sort)) γ (rm_ok _ _ modeled).
   rw (PCUICUnivSubst.closedu_subst_instance ut _ cuS) in e. exact e. }
 assert (hsat : sat_ctx gt v (scons X γ) [mvp_hole_decl body.(ind_sort)]).
 { cbn [sat_ctx mvp_hole_decl decl_type decl_body vass].
   refine (mkAndS ttS (mkAndS _ ttS)).
   exact (transpS (fun Y => X ∈ Y) (sym eS) hX). }
 have hmem := hm v (scons X γ) valid hsat.
 assert (eR : interp gt v (scons X γ) (lift0 1 (subst_instance ui p.(decl_type))) ≡
   interp gt (subst_instance_valuation ui v) γ p.(decl_type)).
 { refine (trans (interp_lift0 gt v 1 _ (scons X γ)) _).
   exact (interp_subst_instance gt v ui _ γ (rm_ok _ _ modeled)). }
 refine (transpS (fun Y => _ ∈ Y) eR _). clear eR.
 refine (transpS (fun Y => Y ∈ _) _ hmem).
 change (subst [H] 0 a0) with (a0 {0 := H}).
 refine (trans _ (sym (interp_subst0 g' wt H a0 Ecap))). fold X.
 refine (trans _ (sym (tau_free_interp gt tg mt caps ut v 1 a0 (scons X Ecap) hfree))).
 have eu := interp_subst_instance gt v ut a0 (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance ut a0 cu) in eu.
 refine (trans eu _).
 refine (interp_closed gt wt 1 a0 _ _ _ hw _).
 intros [|n] hn; [reflexivity|lia].
Qed.

(** Run 18 (M3b): a context whose head entries are closed assumptions
    inhabited by the environment, followed by a satisfied tail. *)
Lemma tau_sat_ctx_pre (g0' : genv) (v' : valuation) γ Δ Γt : sat_ctx g0' v' (fun n => γ (#|Δ| + n)) Γt ->
  (forall i d, nth_error Δ i = Some d -> d.(decl_body) = None) ->
  (forall i d ρ, nth_error Δ i = Some d -> γ i ∈ interp g0' v' ρ d.(decl_type)) ->
  sat_ctx g0' v' γ (Δ ++ Γt).
Proof.
 induction Δ as [|d Δ IH] in γ |- *; intros ht hb' h; cbn [app]; [exact ht|].
 have hb := hb' 0 d eq_refl. destruct d as [na [bd|] ty]; cbn in hb; [discriminate|]. cbn [sat_ctx].
 refine (mkAndS (IH (fun n => γ (S n)) ht (fun i d' hn => hb' (S i) d' hn) (fun i d' ρ hn => h (S i) d' ρ hn)) (mkAndS (h 0 _ _ eq_refl) ttS)).
Qed.

(** Run 18 (M3b): a telescope satisfied at [wt] by universe-closed
    assumptions is a context satisfied at [v]. *)
Lemma tau_tsat_sat_ctx Δ E bs : Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) Δ ->
  tsat gt wt (List.rev Δ) junk bs -> (forall i, E i ≡ tenv gt wt (List.rev Δ) junk bs i) -> sat_ctx gt v E Δ.
Proof. exact (tau_tsat_sat_ctx_g gt (rm_ok _ _ modeled) ut v Δ E bs). Qed.

(** Run 18 (M3b): membership of a parameter-open opaque key argument: the
    capture and parameter environment [Ecap] satisfies [params ,,, Γ1],
    the hole takes the denotation of the direct reference at the
    parameters. *)
Lemma tau_hole_p_mem ui a p γ : tau_hole_p_arg ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros (j & body & a0 & Γ1 & k & -> & found & cu & cuS & hfree & cuT & tfT & hl1 & hty1 & hall & [ht]).
 set (H := tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args mt.(ind_npars) m)).
 have hX := tau_direct_small Ecap m j body tau_cap_env_pars found. fold H in hX.
 set (X := interp g' wt Ecap H) in hX.
 destruct ((realized_sound_in Σ gt φ Σ0 modeled wellformed heq0).1 _ a0 _ ht) as [hw hb].
 destruct hb as [hm _].
 assert (eS : interp gt v Ecap (tSort body.(ind_sort)) ≡ interp gt wt Ecap (tSort body.(ind_sort))).
 { have e := interp_subst_instance gt v ut (tSort body.(ind_sort)) Ecap (rm_ok _ _ modeled).
   rw (PCUICUnivSubst.closedu_subst_instance ut _ cuS) in e. exact e. }
 apply Forall_app in hall as [hall1 hallp].
 assert (hpar : sat_ctx gt v (fun n => Ecap (#|Γ1| + n)) mt.(ind_params)).
 { assert (hts : tsat gt wt (ptel mt) junk Bs).
   { pose proof Bs_fit as fit0. destruct fit0 as [_ fit]. rw firstn_all2 in fit; [lia|]. exact fit. }
   refine (tau_tsat_sat_ctx _ _ Bs hallp hts _). intros i. rw hl1. exact (tau_cap_env_pars i). }
 have hcapb : forall i d, nth_error Γ1 i = Some d -> d.(decl_body) = None.
 { intros i d hd. exact (proj1 (proj1 (Forall_forall _ _) hall1 d (nth_error_In _ _ hd))). }
 assert (hcap : forall i d ρ, nth_error Γ1 i = Some d -> Ecap i ∈ interp gt v ρ d.(decl_type)).
 { intros i d ρ hd. have hB := hty1 i d hd.
   destruct (proj1 (Forall_forall _ _) hall1 d (nth_error_In _ _ hd)) as [hdb hdcu].
   destruct (nth_error_rev_some _ _ _ hB) as [bound hp]. rw capTs_length in bound, hp.
   have free := proj1 (forallb_forall _ _) capTs_free _ (nth_error_In _ _ hp).
   have fit := cs_fit _ _ hp.
   assert (ev : Ecap i ≡ nth (m - S i) cs ∅).
   { unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec i m); [|lia].
     rw rev_nth; [lia|]. now rw cs_length. }
   assert (ec : interp gt wt junk d.(decl_type) ≡ interp gt v ρ d.(decl_type)).
   { have e := interp_subst_instance gt v ut d.(decl_type) ρ (rm_ok _ _ modeled).
     rw (PCUICUnivSubst.closedu_subst_instance ut _ hdcu) in e.
     refine (trans _ (sym e)). exact (interp_closed gt wt 0 _ junk ρ _ free (fun n hn => match Nat.nlt_0_r n hn with end)). }
   exact (transpS (fun Y => Ecap i ∈ Y) ec (transpS (fun x => x ∈ _) (sym ev) fit)). }
 assert (hsat : sat_ctx gt v (scons X Ecap) ((mt.(ind_params) ,,, Γ1) ,, mvp_hole_decl body.(ind_sort))).
 { cbn [sat_ctx mvp_hole_decl decl_type decl_body vass snoc].
   refine (mkAndS (tau_sat_ctx_pre gt v Ecap Γ1 mt.(ind_params) hpar hcapb hcap) (mkAndS _ ttS)).
   exact (transpS (fun Y => X ∈ Y) (sym eS) hX). }
 have hmem := hm v (scons X Ecap) valid hsat.
 assert (eR : interp gt v (scons X Ecap) (lift0 1 (subst_instance ui p.(decl_type))) ≡
   interp gt (subst_instance_valuation ui v) γ p.(decl_type)).
 { refine (trans (interp_lift0 gt v 1 _ (scons X Ecap)) _).
   refine (trans (interp_closed gt v 0 _ _ γ _ tfT (fun n hn => match Nat.nlt_0_r n hn with end)) _).
   exact (interp_subst_instance gt v ui _ γ (rm_ok _ _ modeled)). }
 refine (transpS (fun Y => _ ∈ Y) eR _). clear eR.
 refine (transpS (fun Y => Y ∈ _) _ hmem).
 change (subst [H] 0 a0) with (a0 {0 := H}).
 refine (trans _ (sym (interp_subst0 g' wt H a0 Ecap))). fold X.
 refine (trans _ (sym (tau_free_interp gt tg mt caps ut v k a0 (scons X Ecap) hfree))).
 have eu := interp_subst_instance gt v ut a0 (scons X Ecap) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance ut a0 cu) in eu.
 exact eu.
Qed.

(** Run 21 (ruling 3): membership of an open key argument without block
    occurrence: [Ecap] satisfies [params ,,, Γ1]. *)
(** Run 144: the open-argument membership, generalised over the source of
    the soundness of the argument in the capture environment. *)
Definition tau_open_data ui (p : context_decl) (Γ1 : context) : Prop :=
  closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
  #|Γ1| = m /\
  (forall i d, nth_error Γ1 i = Some d -> nth_error (List.rev capTs) i = Some d.(decl_type)) /\
  Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) (Γ1 ++ mt.(ind_params)).

Lemma tau_open_mem_g ui a p γ Γ1 : tau_open_data ui p Γ1 ->
 (sat_ctx gt v Ecap (mt.(ind_params) ,,, Γ1) ->
   interp g' wt Ecap a ∈ interp gt v Ecap (subst_instance ui p.(decl_type))) ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros (cuT & tfT & hl1 & hty1 & hall) hsnd.
 apply Forall_app in hall as [hall1 hallp].
 assert (hpar : sat_ctx gt v (fun n => Ecap (#|Γ1| + n)) mt.(ind_params)).
 { assert (hts : tsat gt wt (ptel mt) junk Bs).
   { pose proof Bs_fit as fit0. destruct fit0 as [_ fit]. rw firstn_all2 in fit; [lia|]. exact fit. }
   refine (tau_tsat_sat_ctx _ _ Bs hallp hts _). intros i. rw hl1. exact (tau_cap_env_pars i). }
 have hcapb : forall i d, nth_error Γ1 i = Some d -> d.(decl_body) = None.
 { intros i d hd. exact (proj1 (proj1 (Forall_forall _ _) hall1 d (nth_error_In _ _ hd))). }
 assert (hcap : forall i d ρ, nth_error Γ1 i = Some d -> Ecap i ∈ interp gt v ρ d.(decl_type)).
 { intros i d ρ hd. have hB := hty1 i d hd.
   destruct (proj1 (Forall_forall _ _) hall1 d (nth_error_In _ _ hd)) as [hdb hdcu].
   destruct (nth_error_rev_some _ _ _ hB) as [bound hp]. rw capTs_length in bound, hp.
   have free := proj1 (forallb_forall _ _) capTs_free _ (nth_error_In _ _ hp).
   have fit := cs_fit _ _ hp.
   assert (ev : Ecap i ≡ nth (m - S i) cs ∅).
   { unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec i m); [|lia].
     rw rev_nth; [lia|]. now rw cs_length. }
   assert (ec : interp gt wt junk d.(decl_type) ≡ interp gt v ρ d.(decl_type)).
   { have e := interp_subst_instance gt v ut d.(decl_type) ρ (rm_ok _ _ modeled).
     rw (PCUICUnivSubst.closedu_subst_instance ut _ hdcu) in e.
     refine (trans _ (sym e)). exact (interp_closed gt wt 0 _ junk ρ _ free (fun n hn => match Nat.nlt_0_r n hn with end)). }
   exact (transpS (fun Y => Ecap i ∈ Y) ec (transpS (fun x => x ∈ _) (sym ev) fit)). }
 have hsat : sat_ctx gt v Ecap (mt.(ind_params) ,,, Γ1) := tau_sat_ctx_pre gt v Ecap Γ1 mt.(ind_params) hpar hcapb hcap.
 have hmem := hsnd hsat.
 assert (eR : interp gt v Ecap (subst_instance ui p.(decl_type)) ≡
   interp gt (subst_instance_valuation ui v) γ p.(decl_type)).
 { refine (trans (interp_closed gt v 0 _ _ γ _ tfT (fun n hn => match Nat.nlt_0_r n hn with end)) _).
   exact (interp_subst_instance gt v ui _ γ (rm_ok _ _ modeled)). }
 refine (transpS (fun Y => _ ∈ Y) eR _). clear eR.
 exact hmem.
Qed.

Lemma tau_open_mem ui a p γ : tau_open_arg ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros (Γ1 & k & cu & hfree & cuT & tfT & hl1 & hty1 & hall & [ht]).
 refine (tau_open_mem_g ui a p γ Γ1 (conj cuT (conj tfT (conj hl1 (conj hty1 hall)))) _). intros hsat.
 destruct ((realized_sound_in Σ gt φ Σ0 modeled wellformed heq0).1 _ a _ ht) as [hw hb].
 destruct hb as [hm _].
 have hmem := hm v Ecap valid hsat.
 refine (transpS (fun Y => Y ∈ _) _ hmem).
 refine (trans _ (sym (tau_free_interp gt tg mt caps ut v k a Ecap hfree))).
 have eu := interp_subst_instance gt v ut a Ecap (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance ut a cu) in eu.
 exact eu.
Qed.

Lemma tau_arg_mem ui (cu : closedu_instance 0 ui) a p γ : tau_arg_g ui a p ->
 interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type).
Proof.
 intros [_ [h|[h|[h|h]]]]; [exact (tau_arg_r14_mem ui cu a p γ h)|exact (tau_hole_mem ui a p γ h)|exact (tau_hole_p_mem ui a p γ h)|exact (tau_open_mem ui a p γ h)].
Qed.

(** Run 144: the key-fit lemmas are generic over the argument predicate
    [Pa], given its soundness in the capture environment. *)
Section ArgPred.
Context (Pa : Instance.t -> term -> context_decl -> Prop) (ui : Instance.t)
  (hPb : forall a p, Pa ui a p -> p.(decl_body) = None)
  (hPa : forall a p γ, Pa ui a p ->
     interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type)).

Lemma tau_args_tsatg args ps γ :
 Forall2 (Pa ui) args ps -> tsat gt (subst_instance_valuation ui v) ps γ (map (interp g' wt Ecap) args).
Proof.
 intros h. induction h as [|a p args ps ha _ IH] in γ |- *; [exact ttS|].
 cbn. rw (hPb a p ha). split; [exact (hPa a p γ ha)|exact (IH _)].
Qed.
End ArgPred.

Lemma tau_args_tsat ui (cu : closedu_instance 0 ui) args ps γ :
 Forall2 (tau_arg_g ui) args ps -> tsat gt (subst_instance_valuation ui v) ps γ (map (interp g' wt Ecap) args).
Proof. exact (tau_args_tsatg tau_arg_g ui (fun a p ha => proj1 ha) (tau_arg_mem ui cu) args ps γ). Qed.

Theorem tau_key_pars_fit ui (cu : closedu_instance 0 ui) cmd args :
 #|cmd.(ind_params)| = cmd.(ind_npars) ->
 Forall2 (tau_arg_g ui) args (List.rev cmd.(ind_params)) ->
 pars_fit gt cmd (subst_instance_valuation ui v) (map (interp g' wt Ecap) args).
Proof.
 intros hn hargs. have hlen := Forall2_length hargs. rw List.length_rev in hlen.
 split.
 - rw length_map hlen hn Nat.leb_refl. exact ttS.
 - rw firstn_all2; [rw length_map; lia|]. exact (tau_args_tsat ui cu args _ junk hargs).
Qed.

(** Run 12 (D): dependent key arguments.  Argument [i] is read against the
    parameter type instantiated by the earlier arguments [prev] (most recent
    first); an earlier argument whose variable occurs in the type is safe:
    universe-closed and free of the block, so it denotes the same set in the
    target model and in the container model. *)
Definition tau_dsafe (t : term) : Prop := closedu 0 t /\ tau_free tg 0 t.

(* Run 49 (perf): the two elimination schemes are written by hand (the
   automatic generation costs about 0.8 s each here). *)
Unset Elimination Schemes.
Inductive tau_dargs ui : list term -> list term -> context -> Prop :=
| tau_dargs_nil prev : tau_dargs ui prev [] []
| tau_dargs_cons prev a p args ps :
    p.(decl_body) = None ->
    tau_arg_g ui a (mvp_inst_decl ui prev p) ->
    (forall j, j < #|prev| -> noccur_between j 1 (subst_instance ui p.(decl_type)) = false -> tau_dsafe (nth j prev (tRel 0))) ->
    tau_dargs ui (a :: prev) args ps -> tau_dargs ui prev (a :: args) (p :: ps).
Set Elimination Schemes.
Definition tau_dargs_ind ui (P : list term -> list term -> context -> Prop)
  (f : forall prev, P prev [] [])
  (f0 : forall prev a p args ps, p.(decl_body) = None -> tau_arg_g ui a (mvp_inst_decl ui prev p) ->
     (forall j, j < #|prev| -> noccur_between j 1 (subst_instance ui p.(decl_type)) = false -> tau_dsafe (nth j prev (tRel 0))) ->
     tau_dargs ui (a :: prev) args ps -> P (a :: prev) args ps -> P prev (a :: args) (p :: ps)) :
  forall prev l c, tau_dargs ui prev l c -> P prev l c :=
  fix F prev l c (t : tau_dargs ui prev l c) {struct t} : P prev l c :=
    match t in tau_dargs _ prev l c return P prev l c with
    | tau_dargs_nil prev => f prev
    | tau_dargs_cons prev a p args ps e h h' t' => f0 prev a p args ps e h h' t' (F (a :: prev) args ps t')
    end.
Register Scheme tau_dargs_ind as ind_nodep for tau_dargs.
Definition tau_dargs_sind ui (P : list term -> list term -> context -> SProp)
  (f : forall prev, P prev [] [])
  (f0 : forall prev a p args ps, p.(decl_body) = None -> tau_arg_g ui a (mvp_inst_decl ui prev p) ->
     (forall j, j < #|prev| -> noccur_between j 1 (subst_instance ui p.(decl_type)) = false -> tau_dsafe (nth j prev (tRel 0))) ->
     tau_dargs ui (a :: prev) args ps -> P (a :: prev) args ps -> P prev (a :: args) (p :: ps)) :
  forall prev l c, tau_dargs ui prev l c -> P prev l c :=
  fix F prev l c (t : tau_dargs ui prev l c) {struct t} : P prev l c :=
    match t in tau_dargs _ prev l c return P prev l c with
    | tau_dargs_nil prev => f prev
    | tau_dargs_cons prev a p args ps e h h' t' => f0 prev a p args ps e h h' t' (F (a :: prev) args ps t')
    end.

Lemma tau_dargs_length ui prev args ps : tau_dargs ui prev args ps -> #|args| = #|ps|.
Proof. induction 1; cbn; congruence. Qed.

Lemma tau_dsafe_interp ui (cu : closedu_instance 0 ui) t γ γ' : tau_dsafe t ->
 interp g' wt γ t ≡ interp gt (subst_instance_valuation ui v) γ' t.
Proof.
 intros [hcu hf]. refine (trans (tau_free_interp gt tg mt caps ut v 0 t γ hf) _).
 refine (trans (interp_closed gt wt 0 t γ γ' _ hf (fun n hn => match Nat.nlt_0_r n hn with end)) _).
 have e := interp_closedu_instance gt ui ut v γ' t (rm_ok _ _ modeled) cu.
 rw (PCUICUnivSubst.closedu_subst_instance ui t hcu) in e. exact e.
Qed.

Fixpoint tau_dargsf (Pa : Instance.t -> term -> context_decl -> Prop) ui (prev args : list term) (ps : context) : Prop :=
 match args, ps with
 | [], [] => True
 | a :: args, p :: ps =>
    p.(decl_body) = None /\ Pa ui a (mvp_inst_decl ui prev p) /\
    (forall j, j < #|prev| -> noccur_between j 1 (subst_instance ui p.(decl_type)) = false -> tau_dsafe (nth j prev (tRel 0))) /\
    tau_dargsf Pa ui (a :: prev) args ps
 | _, _ => False
 end.

Lemma tau_dargs_f ui prev args ps : tau_dargs ui prev args ps -> tau_dargsf tau_arg_g ui prev args ps.
Proof. induction 1 as [prev|prev a p args ps e h h' _ IH]; cbn; [exact I|]. exact (conj e (conj h (conj h' IH))). Qed.

Lemma tau_dargsf_length Pa ui prev args ps : tau_dargsf Pa ui prev args ps -> #|args| = #|ps|.
Proof.
 induction args as [|a args IH] in prev, ps |- *; destruct ps as [|p ps]; cbn; try (intros []; fail); [reflexivity|].
 intros (_ & _ & _ & h). f_equal. exact (IH _ _ h).
Qed.

Lemma tau_dargs_tsatg Pa ui (cu : closedu_instance 0 ui)
 (hPa : forall a p γ, Pa ui a p ->
    interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type)) prev args ps γ :
 tau_dargsf Pa ui prev args ps ->
 (forall j, j < #|prev| -> γ j ≡ interp g' wt Ecap (nth j prev (tRel 0))) ->
 tsat gt (subst_instance_valuation ui v) ps γ (map (interp g' wt Ecap) args).
Proof.
 induction args as [|a args IH] in prev, ps, γ |- *; destruct ps as [|p ps]; cbn;
   try (intros []; fail); [intros _ _; exact ttS|].
 intros (hb & ha & hs & h) hγ. rw hb. split.
 - set (V := subst_instance_valuation ui v).
   set (X := subst_instance ui p.(decl_type)).
   set (γ1 := fun i => γ (i + #|prev|)).
   have hm := hPa a _ γ1 ha. cbn [mvp_inst_decl decl_type vass] in hm.
   refine (transpS (fun Z => _ ∈ Z) _ (transpS (fun Z => _ ∈ Z) (interp_subst_list gt V prev X γ1) hm)).
   refine (trans _ (interp_closedu_instance gt ui ui v γ p.(decl_type) (rm_ok _ _ modeled) cu)).
   refine (interp_noccur gt V X (fun k => noccur_between k 1 X) _ γ (fun k hk => hk) _).
   intros i hi. unfold ctx_env. destruct (Nat.ltb_spec i #|prev|) as [hlt|hge].
   + rw (nth_indep _ ∅ (interp gt V γ1 (tRel 0))); [rw length_map; exact hlt|]. rw map_nth.
     have hsafe := hs i hlt hi.
     exact (sym (trans (hγ i hlt) (tau_dsafe_interp ui cu _ Ecap γ1 hsafe))).
   + unfold γ1. have -> : i - #|prev| + #|prev| = i by lia. reflexivity.
 - refine (IH (a :: prev) ps _ h _). intros [|j] hj; cbn; [reflexivity|]. apply hγ. cbn in hj. lia.
Qed.

Lemma tau_dargs_tsat ui (cu : closedu_instance 0 ui) prev args ps γ : tau_dargs ui prev args ps ->
 (forall j, j < #|prev| -> γ j ≡ interp g' wt Ecap (nth j prev (tRel 0))) ->
 tsat gt (subst_instance_valuation ui v) ps γ (map (interp g' wt Ecap) args).
Proof.
 intros h. exact (tau_dargs_tsatg tau_arg_g ui cu (fun a p γ0 ha => tau_arg_mem ui cu a p γ0 ha) prev args ps γ (tau_dargs_f _ _ _ _ h)).
Qed.

Definition tau_key_args ui args ps : Prop := Forall2 (tau_arg_g ui) args ps \/ tau_dargs ui [] args ps.

Definition tau_key_argsg Pa ui args ps : Prop := Forall2 (Pa ui) args ps \/ tau_dargsf Pa ui [] args ps.

Theorem tau_key_pars_fit_anyg Pa ui (cu : closedu_instance 0 ui)
 (hPb : forall a p, Pa ui a p -> p.(decl_body) = None)
 (hPa : forall a p γ, Pa ui a p ->
     interp g' wt Ecap a ∈ interp gt (subst_instance_valuation ui v) γ p.(decl_type)) cmd args :
 #|cmd.(ind_params)| = cmd.(ind_npars) ->
 tau_key_argsg Pa ui args (List.rev cmd.(ind_params)) ->
 pars_fit gt cmd (subst_instance_valuation ui v) (map (interp g' wt Ecap) args).
Proof.
 intros hn hargs.
 assert (hlen : #|args| = #|cmd.(ind_params)|).
 { rw -(List.length_rev cmd.(ind_params)).
   destruct hargs as [h|h]; [exact (Forall2_length h)|exact (tau_dargsf_length _ _ _ _ _ h)]. }
 split.
 - rw length_map hlen hn Nat.leb_refl. exact ttS.
 - rw firstn_all2; [rw length_map; lia|]. destruct hargs as [h|h].
   + exact (tau_args_tsatg Pa ui hPb hPa args _ junk h).
   + exact (tau_dargs_tsatg Pa ui cu hPa [] args _ junk h
       (fun j hj => match Nat.nlt_0_r j hj with end)).
Qed.

Theorem tau_key_pars_fit_any ui (cu : closedu_instance 0 ui) cmd args :
 #|cmd.(ind_params)| = cmd.(ind_npars) ->
 tau_key_args ui args (List.rev cmd.(ind_params)) ->
 pars_fit gt cmd (subst_instance_valuation ui v) (map (interp g' wt Ecap) args).
Proof.
 intros hn hargs. refine (tau_key_pars_fit_anyg tau_arg_g ui cu (fun a p ha => proj1 ha) (tau_arg_mem ui cu) cmd args hn _).
 destruct hargs as [h|h]; [left; exact h|right; exact (tau_dargs_f _ _ _ _ h)].
Qed.
End KeyFit.

(** ** The source block of a compiled target with captures *)
Lemma mvp_cap_index_nth occ i : In i occ -> nth (mvp_cap_index occ i) occ 0 = i.
Proof.
 induction occ as [|j occ IH]; cbn; [intros []|]. intros h.
 destruct (Nat.eqb_spec i j) as [->|neq]; [reflexivity|]. apply IH. destruct h; [congruence|assumption].
Qed.

Lemma mvp_cap_index_lt occ i : In i occ -> mvp_cap_index occ i < #|occ|.
Proof.
 induction occ as [|j occ IH]; cbn; [intros []|]. intros h.
 destruct (Nat.eqb_spec i j) as [->|neq]; [lia|]. apply -> Nat.succ_lt_mono. apply IH. destruct h; [congruence|assumption].
Qed.

(** Abstracting the captured variables of a key argument. *)
Lemma interp_abstract g w E E' occ q a :
 (forall i, i < q -> ~ In i occ -> noccur_between i 1 a) ->
 (forall i, In i occ -> i < q -> E' (mvp_cap_index occ i) ≡ E i) ->
 (forall i, E' (#|occ| + i) ≡ E (q + i)) ->
 interp g w E a ≡ interp g w E' (mvp_abstract occ q a).
Proof.
 intros hno hcap hsh. unfold mvp_abstract. apply sym.
 refine (trans (interp_subst g w _ 0 _ _) _).
 refine (trans (interp_lift g w _ _ _ _) _).
 apply (interp_noccur g w a (fun i => (i <? q) && negb (existsb (Nat.eqb i) occ))).
 - intros k hk. move: hk => /andP [/Nat.ltb_lt hk hn]. apply hno; [exact hk|]. intro hin.
   have ex : existsb (Nat.eqb k) occ = true.
   { apply existsb_exists. exists k. split; [exact hin|apply Nat.eqb_refl]. }
   rw ex in hn. discriminate.
 - intros i hi. cbv beta. unfold subst_env. rw length_map length_seq.
   destruct (Nat.ltb_spec i q) as [lt|ge].
   + cbn in hi. apply negb_false_iff in hi.
     destruct (Nat.ltb_spec i 0); [lia|]. rw Nat.sub_0_r.
     destruct (Nat.ltb_spec i q); [|lia].
     set f := fun i => if existsb (Nat.eqb i) occ then tRel (mvp_cap_index occ i) else tRel 0.
     rw (nth_indep _ (tRel 0) (f 0)); [rw length_map length_seq; lia|].
     rw (map_nth f (seq 0 q) 0 i).
     rw seq_nth; [lia|]. cbn [Nat.add]. unfold f. rw hi. cbn [interp].
     apply hcap; [|exact lt]. apply existsb_exists in hi as [x [hx ex]]. apply Nat.eqb_eq in ex. now subst x.
   + destruct (Nat.ltb_spec (#|occ| + i) 0); [lia|]. rw Nat.sub_0_r.
     destruct (Nat.ltb_spec (#|occ| + i) q); [lia|].
     replace (#|occ| + i - q) with (#|occ| + (i - q)) by lia.
     refine (trans (hsh _) _). now replace (q + (i - q)) with i by lia.
Qed.

Lemma mvp_abstract_rename f occ q a :
 nested_map_names f (mvp_abstract occ q a) = mvp_abstract occ q (nested_map_names f a).
Proof.
 unfold mvp_abstract. rw nested_map_names_subst nested_map_names_lift map_map. f_equal.
 apply map_ext. intro i. now destruct existsb.
Qed.

Lemma decompose_prods_wfm_head (P : kername -> bool) k t s Δ ind u args s' :
  wfm P k t -> PCUICInductiveRenaming.decompose_prods t s = (Δ, tInd ind u args, s') -> P ind.(inductive_mind).
Proof.
  induction t in k, s, Δ, s' |- *; cbn; try (intros _ h; discriminate h);
    try (intros ht h; exact (IHt _ _ _ _ ht h)).
  - intros ht. destruct (PCUICInductiveRenaming.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros h.
    injection h as <- -> _. apply andb_prop in ht as [_ hB]. exact (IHt2 _ _ _ _ hB e).
  - intros ht h. injection h as <- <- <- <- _. apply andb_prop in ht as [h _]. exact h.
  - intros ht h. apply andb_prop in ht as [_ hf]. exact (IHt2 _ _ _ _ hf h).
Qed.

Section TContainer.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv) (hg0 : genv_ok g0) (gt : genv) (hgt : genv_ok gt)
  (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
(* Run 27: the run 26 hypothesis [mvp_cx = false] is gone: the lambda case
   of [tau_inner_arg] also reads the C3 capture [0] (the lambda variable). *)
(** Run 142: the oracle soundness facts below ([tau_xokw_mem],
    [tau_nok_sound] and the lemmas they use) do not depend on the target
    block being [mvp_compile]: they are stated in [TContainerMt] for any
    target block [mt] (the born route instantiates it with its own block),
    and the original names below are thin instances at [mvp_compile]. *)
Section TContainerMt.
Context (mt : mutual_inductive_body).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let g' := tau_target_genv_at gt tg mt caps.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (tgof : genv_target_of tg g0 gt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (copy : mvp_copy_capb rest kn tg md = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md cmd) (global_levels univs))
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  (blk : tau_block_okb tg mt = true).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.

Lemma tau_lookup_rest_mt c d : lookup_global rest c = Some d -> lookup_global (declarations Σt) c = Some d.
Proof.
 intros h. cbn. case: eqb_spec => [e|_]; [|exact h]. subst c.
 move: ftg => /fresh_global_iff_lookup_global_None. congruence.
Qed.

(** A term checked in the rest of the environment does not mention the target. *)
Lemma tau_free_of_check_mt ue (hue : mvp_ue_ok ue (global_levels univs)) x T :
  mvp_check (lookup_global rest) mvp_mono_inst [] x T -> mvp_ufreeb ue x -> tau_free tg 0 x = true.
Proof.
 intros hck hfree.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 have ht : (Σr, φ) ;;; [] |- x : T.
 { exact (mvp_check_sound _ _ (Σr, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] x _ hck localenv_nil (mvp_ufreeb_wf _ ue x hue' hfree)). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1 as hw.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

(** E2 stage 1b: the same from a typing derivation. *)
Lemma tau_free_of_typing_mt x T : (Σr, φ) ;;; [] |- x : T -> tau_free tg 0 x = true.
Proof.
 intros ht.
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] x _ ht).1 as hw.
 unfold tau_free. refine (wfm_impl _ _ 0 x _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

(** Run 14 (X): an argument accepted by the closed-argument oracle
    [mvp_xokb] denotes an element of its domain, in the target environment
    read through τ, at any instance (both are universe-closed). *)
Lemma tau_xtype_free_mt ue (hue : mvp_ue_ok ue (global_levels univs)) A :
  mvp_xtypeb ue rest A = true -> tau_free tg 0 A = true.
Proof.
 rw /mvp_xtypeb. case/andP => hfA.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 case ei : (mvp_infer (lookup_global rest) mvp_mono_inst [] A) => [T|]; [|discriminate].
 destruct T; try discriminate. move=> _.
 exact (tau_free_of_typing_mt A _ (mvp_infer_sound _ _ (Σr, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) A [] _ ei localenv_nil
     (mvp_ufreeb_wf _ ue A hue' hfA))).
Qed.

Lemma tau_xok_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut γ x A :
  mvp_xokb ue rest x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 rw /mvp_xokb /mvp_xtypeb.
 move=> h.
 destruct (andb_prop _ _ h) as [h1 hxt]. destruct (andb_prop _ _ h1) as [h2 hck].
 destruct (andb_prop _ _ h2) as [h3 _]. destruct (andb_prop _ _ h3) as [h4 hcuA].
 destruct (andb_prop _ _ h4) as [h5 _]. destruct (andb_prop _ _ h5) as [hcu hfx].
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 have hueT : mvp_ue_ok ue (global_ext_levels (Σt, φ)) := hue'.
 have freex := tau_free_of_check_mt ue hue x A hck hfx.
 have freeA := tau_xtype_free_mt ue hue A hxt.
 have ht : (Σt, φ) ;;; [] |- x : A.
 { exact (mvp_check_sound _ _ (Σt, φ) (fun _ => eq_refl) (mvp_mono_inst_sound _) [] x _
     (mvp_check_mono _ _ _ tau_lookup_rest_mt _ _ _ hck) localenv_nil (mvp_ufreeb_wf _ ue x hueT hfx)). }
 destruct ((realized_sound_in Σt gt φ Σr modeled wfr eq_refl).1 [] x _ ht) as [_ hb].
 destruct hb as [hm _].
 have mm := hm v γ valid ttS.
 have e1 := interp_subst_instance gt v ut x γ (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance ut x hcu) in e1.
 have e2 := interp_subst_instance gt v ut A γ (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance ut A hcuA) in e2.
 have mm' := transp2S (fun X Y => X ∈ Y) e1 e2 mm.
 refine (transp2S (fun X Y => X ∈ Y) (sym (interp_genv g' gt _ 0 x γ _ freex (tau_target_genv_at_agree gt tg mt caps)))
   (sym (interp_genv g' gt _ 0 A γ _ freeA (tau_target_genv_at_agree gt tg mt caps))) mm').
Qed.

(** The capture telescope of a key is free of the target. *)
Lemma tau_caps_free_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk : mvp_cap_tel_wb ue rest mvp_wx capsk = true ->
  forallb (tau_free tg 0) (map nb_type capsk) = true.
Proof.
 intros h. apply forallb_forall. intros B hB. apply in_map_iff in hB as [nb [<- hnb]].
 have hb := mvp_cap_tel_wb_in ue rest _ _ nb h hnb.
 destruct (mvp_cap_binder_wb_inv ue rest nb hb) as [_ [_ [_ [[[hfree hck]|[L [eL [hlv [hck|hck]]]]]|[hpx [L [eL [hlv hck]]]]]]]].
 - exact (tau_free_of_check_mt ue hue _ _ hck hfree).
 - (* run 32 (N4): typed by the application-aware inference *)
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { intros l hl. apply LevelSet.union_spec. right. move: hue. rw eL. intros hue. exact (hue l hl). }
   exact (tau_free_of_typing_mt _ _
     (NestedMvpInfer.mvp_check_app_sound _ _ (Σr, φ) (fun _ => eq_refl) (NestedMvpInfer.mvp_poly_inst_sound _) (hup := hup)
        [] _ _ hck localenv_nil (NestedMvpInfer.mvp_levels_wb_wf _ L _ hL hlv))).
 - (* run 117 (T2): the recorded sort is equal to the inferred one for the oracle *)
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { intros l hl. apply LevelSet.union_spec. right. move: hue. rw eL. intros hue. exact (hue l hl). }
   exact (tau_free_of_typing_mt _ _
     (NestedMvpCapSort.mvp_cap_sort_cvb_sound (lookup_global rest) (Σr, φ) (fun _ => eq_refl) (hup := hup) L _ _ hL hlv hck)).
 - (* run 175 (cert 23): the [Prop]-aware level test, at [mvp_px] *)
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { intros l hl. apply LevelSet.union_spec. right. move: hue. rw eL. intros hue. exact (hue l hl). }
   exact (tau_free_of_typing_mt _ _
     (NestedMvpInfer.mvp_check_app_sound _ _ (Σr, φ) (fun _ => eq_refl) (NestedMvpInfer.mvp_poly_inst_sound _) (hup := hup)
        [] _ _ hck localenv_nil (NestedMvpInfer.mvp_levels_wbx_wf _ true L _ (fun _ => mvp_px_ok hpx) hL hlv))).
Qed.

(** Run 15 (K'): an argument accepted by the opaque-key (hole) arm has the
    semantic hole form: the inferencer's typing of [a0] under the hole is
    read in [Σr], hence target-free, and moved to [Σt] by lookup agreement. *)
Lemma tau_lookup_agree_mt : PCUICWeakeningEnv.lookup_agree Σr Σt.
Proof.
 split; cbn.
 - apply incl_cs_refl.
 - intros c d h. exact (tau_lookup_rest_mt c d h).
 - intros x hx. right. exact hx.
 - apply Retroknowledge.extends_refl.
Qed.

(** Run 44 (B'): a term typed in the environment without the block reads
    the same in the target environment through τ at any instance (when it
    is universe-closed): it does not mention the target. *)
Lemma tau_reinterp_mt ut Γ x T γ : (Σr, φ) ;;; Γ |- x : T -> closedu 0 x = true ->
  interp g' (subst_instance_valuation ut v) γ x ≡ interp gt v γ x.
Proof.
 intros ht hcu.
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 Γ x _ ht).1 as hw.
 have free : wfm (fun c => negb (c == tg)) #|Γ| x = true.
 { refine (wfm_impl _ _ _ x _ hw). intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e). }
 have e1 := interp_subst_instance gt v ut x γ (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance ut x hcu) in e1.
 exact (trans (interp_genv g' gt _ #|Γ| x γ _ free (tau_target_genv_at_agree gt tg mt caps)) (sym e1)).
Qed.

Lemma tau_reinterp0_mt ut B T γ1 γ2 : (Σr, φ) ;;; [] |- B : T -> closedu 0 B = true ->
  interp g' (subst_instance_valuation ut v) γ1 B ≡ interp gt v γ2 B.
Proof.
 intros ht hcu.
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 [] B _ ht).1 as hw.
 refine (trans (tau_reinterp_mt ut [] B T γ1 ht hcu) _).
 refine (interp_closed gt v 0 B γ1 γ2 _ hw _).
 intros n hn. destruct (Nat.nlt_0_r _ hn).
Qed.

Lemma tau_sat_ctx_of_mt Γ0 : forall γ0, (forall d, In d Γ0 -> d.(decl_body) = None) ->
  (forall i d, nth_error Γ0 i = Some d -> γ0 i ∈ interp gt v (fun k => γ0 (S i + k)) d.(decl_type)) ->
  sat_ctx gt v γ0 Γ0.
Proof.
 induction Γ0 as [|d Γ0 IH]; intros γ0 hb hm; cbn [sat_ctx]; [exact ttS|].
 refine (mkAndS (IH (fun n => γ0 (S n)) (fun d' hd => hb d' (or_intror hd)) (fun i d' hn => hm (S i) d' hn))
   (mkAndS (hm 0 d eq_refl) _)).
 have e := hb d (or_introl eq_refl). destruct (decl_body d); [discriminate e|exact ttS].
Qed.

Lemma mvp_xo_rels_nth_mt n k : forall i, i < k -> nth i (mvp_xo_rels n k) (tRel 0) = tRel (n + i).
Proof.
 induction k in n |- *; intros i hi; [lia|]. destruct i; cbn.
 - by rw Nat.add_0_r.
 - rw IHk; [lia|]. f_equal. lia.
Qed.

(** Run 190: the membership read off the typing produced by an
    open-argument oracle (the statement of [mvp_xoko_c_typed]). *)
Lemma tau_xoko_typed_mem_mt ut doms γ x A
 n Γ0 x0 (em : map decl_type Γ0 = skipn n doms) (eb : forall d, In d Γ0 -> d.(decl_body) = None)
 (ex : x = subst (mvp_xo_rels n #|Γ0|) 0 x0)
 (hwfu : forallb (mvp_wfu 0) (skipn n doms)) (hcul : forallb (closedu 0) (skipn n doms))
 (hcux : closedu 0 x0) (hcuA : closedu 0 A) (hwA : mvp_wfu 0 A)
 (ht : (Σr, φ) ;;; Γ0 |- x0 : A) (s : sort) (tA : (Σr, φ) ;;; Γ0 |- A : tSort s)
 (tl : forall B, In B (skipn n doms) -> sigT (fun s : sort => (Σr, φ) ;;; [] |- B : tSort s)) :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd.
 set (wt := subst_instance_valuation ut v) in *.
 set (γ0 := fun i => γ (n + i)).
 have htT : (Σt, φ) ;;; Γ0 |- x0 : A.
 { exact (PCUICWeakeningEnvTyp.weakening_env_typing_lookup
     (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σr, φ) _ _ _ ht Σt tau_lookup_agree_mt). }
 destruct ((realized_sound_in Σt gt φ Σr modeled wfr eq_refl).1 Γ0 x0 _ htT) as [hwx hb].
 destruct hb as [hm _].
 assert (sat : sat_ctx gt v γ0 Γ0).
 { apply tau_sat_ctx_of_mt; [exact eb|]. intros i d hn.
   have hB : nth_error (skipn n doms) i = Some d.(decl_type) by rw -em nth_error_map hn.
   have hin := nth_error_In _ _ hB.
   destruct (tl _ hin) as [sB tB].
   have hcu := proj1 (forallb_forall _ _) hcul _ hin.
   have hwf := proj1 (forallb_forall _ _) hwfu _ hin.
   rw nth_error_skipn in hB.
   exact (transpS (fun Y => γ0 i ∈ Y) (tau_reinterp0_mt ut _ _ junk _ tB hcu) (hd (n + i) _ hB hwf)). }
 have mm := hm v γ0 valid sat.
 assert (ex1 : interp g' wt γ x ≡ interp gt v γ0 x0).
 { rw ex. refine (trans (interp_subst g' wt _ 0 x0 γ) _).
   refine (trans _ (tau_reinterp_mt ut Γ0 x0 A γ0 ht hcux)).
   refine (interp_closed g' wt #|Γ0| x0 _ _ (fun _ => true) (wfm_impl _ _ _ x0 (fun _ _ => eq_refl) hwx) _).
   intros i hi. unfold subst_env. cbn [Nat.ltb Nat.leb].
   rw Nat.sub_0_r mvp_xo_rels_len (proj2 (Nat.ltb_lt _ _) hi) (mvp_xo_rels_nth_mt n _ i hi). reflexivity. }
 assert (eA1 : interp g' wt γ A ≡ interp gt v γ0 A).
 { refine (trans _ (tau_reinterp_mt ut Γ0 A _ γ0 tA hcuA)).
   refine (interp_closed g' wt 0 A γ γ0 _ (mvp_wfu_wfm 0 A hwA) _).
   intros i hi. destruct (Nat.nlt_0_r _ hi). }
 exact (transp2S (fun X Y => X ∈ Y) (sym ex1) (sym eA1) mm).
Qed.

(** Run 44 (B'): an argument accepted by the open-argument oracle
    [mvp_xoko] denotes an element of its domain, as soon as the variables
    of the usable entries of [doms] denote elements of these entries. *)
Lemma tau_xoko_c_mem_mt cvy
 (hcvy : NestedMvpConv.mvp_cv_sound (Σr, φ) cvy)
 ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko_c rest cvy ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 destruct (mvp_xoko_c_typed (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (Σr, φ) wfr rest (fun _ => eq_refl) cvy hcvy ue hue' doms x A h)
   as (n & Γ0 & x0 & em & eb & ex & hcx & hwfu & hcul & hcux & hcuA & hcA & hwA & hw0 & ht & [s tA] & tl).
 exact (tau_xoko_typed_mem_mt ut doms γ x A n Γ0 x0 em eb ex hwfu hcul hcux hcuA hwA ht s tA tl hd).
Qed.

(** Run 163: the instances of the generic lemma at the run 53
    conversion and at its extension by the lowering of a lifted inferred
    type. *)
Lemma tau_xoko_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko rest ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h. exact (tau_xoko_c_mem_mt (mvp_xo_cvy rest)
   (mvp_xo_cvy_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (Σr, φ) wfr rest (fun _ => eq_refl)) ue hue ut doms γ x A hd h).
Qed.

Lemma tau_xoku_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko_c rest (mvp_xo_cvu rest) ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h. exact (tau_xoko_c_mem_mt (mvp_xo_cvu rest)
   (mvp_xo_cvu_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (Σr, φ) wfr rest (fun _ => eq_refl)) ue hue ut doms γ x A hd h).
Qed.

(** Run 204 (C2b): the open-argument oracle at the level test admitting
    [Prop] under [mvp_px] ([mvp_xoko_cl]); [mvp_px_ok] gives the flag. *)
Lemma tau_xokcl_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko_cl rest (@mvp_px hxf) (mvp_xo_cvu rest) ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 destruct (mvp_xoko_cl_typed (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (Σr, φ) wfr rest (fun _ => eq_refl) (@mvp_px hxf) (@mvp_px_ok cf hxf hpxs) (mvp_xo_cvu rest)
     (mvp_xo_cvu_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (Σr, φ) wfr rest (fun _ => eq_refl)) ue hue' doms x A h)
   as (n & Γ0 & x0 & em & eb & ex & hcx & hwfu & hcul & hcux & hcuA & hcA & hwA & hw0 & ht & [s tA] & tl).
 exact (tau_xoko_typed_mem_mt ut doms γ x A n Γ0 x0 em eb ex hwfu hcul hcux hcuA hwA ht s tA tl hd).
Qed.

(** Run 189 (T1): the oracle after the strengthening of the domain list
    ([mvp_xoko_s]): the kept entries are read at the variables they stand
    for in [doms], by the substitution checked by the oracle. *)
Lemma tau_xokus_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko_s rest (mvp_xo_cvu rest) ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h.
 destruct (mvp_xoko_s_inv rest _ _ _ _ _ h) as (d' & s & x' & el & hn & ex & h').
 set (wt := subst_instance_valuation ut v) in *.
 set (γ' := subst_env g' wt s 0 γ).
 assert (hd' : forall j B, nth_error d' j = Some B -> mvp_wfu 0 B = true ->
     γ' j ∈ interp g' wt junk B).
 { intros j B hj hw. destruct (hn j B hj) as [k [e1 e2]].
   have hl : j < #|s| by (rw el; apply nth_error_Some_length in hj; exact hj).
   unfold γ', subst_env. cbn [Nat.ltb Nat.leb].
   rw Nat.sub_0_r (proj2 (Nat.ltb_lt _ _) hl) (nth_error_nth _ _ _ e1). exact (hd k B e2 hw). }
 have hm := tau_xoku_mem_mt ue hue ut d' γ' x' A hd' h'.
 destruct (mvp_xoko_c_inv rest _ _ _ _ _ h')
   as (b & L & n & Γ0 & x0 & s0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hwA & _).
 assert (ex1 : interp g' wt γ x ≡ interp g' wt γ' x').
 { rw ex. exact (interp_subst g' wt s 0 x' γ). }
 assert (eA1 : interp g' wt γ A ≡ interp g' wt γ' A).
 { refine (interp_closed g' wt 0 A γ γ' _ (mvp_wfu_wfm 0 A hwA) _).
   intros i hi. destruct (Nat.nlt_0_r _ hi). }
 exact (transp2S (fun X Y => X ∈ Y) (sym ex1) (sym eA1) hm).
Qed.

(** Run 190 (T1): the open-argument oracle with the projection case
    ([mvp_xoko_p], ModelNestedTauSource.v), and after the strengthening of the
    domain list ([mvp_xoko_sp]). *)
Lemma tau_xokp_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko_p rest (mvp_xo_cvu rest) ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h.
 have hue' : mvp_ue_ok ue (global_ext_levels (Σr, φ)).
 { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
 destruct (mvp_xoko_p_typed (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (Σr, φ) wfr rest (fun _ => eq_refl) _
     (mvp_xo_cvu_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (Σr, φ) wfr rest (fun _ => eq_refl)) ue hue' doms x A h)
   as (n & Γ0 & x0 & em & eb & ex & hcx & hwfu & hcul & hcux & hcuA & hcA & hwA & hw0 & ht & [s tA] & tl).
 exact (tau_xoko_typed_mem_mt ut doms γ x A n Γ0 x0 em eb ex hwfu hcul hcux hcuA hwA ht s tA tl hd).
Qed.

Lemma tau_xokps_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko_sp rest (mvp_xo_cvu rest) ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hd h.
 destruct (mvp_xo_strw_inv _ _ _ h) as (d' & s & x' & el & hn & ex & h').
 set (wt := subst_instance_valuation ut v) in *.
 set (γ' := subst_env g' wt s 0 γ).
 assert (hd' : forall j B, nth_error d' j = Some B -> mvp_wfu 0 B = true ->
     γ' j ∈ interp g' wt junk B).
 { intros j B hj hw. destruct (hn j B hj) as [k [e1 e2]].
   have hl : j < #|s| by (rw el; apply nth_error_Some_length in hj; exact hj).
   unfold γ', subst_env. cbn [Nat.ltb Nat.leb].
   rw Nat.sub_0_r (proj2 (Nat.ltb_lt _ _) hl) (nth_error_nth _ _ _ e1). exact (hd k B e2 hw). }
 have hm := tau_xokp_mem_mt ue hue ut d' γ' x' A hd' h'.
 destruct (mvp_xoko_gp_inv rest _ _ (fun _ _ h => h) _ _ _ _ h')
   as (L & n & Γ0 & x0 & s0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hwA & _).
 assert (ex1 : interp g' wt γ x ≡ interp g' wt γ' x').
 { rw ex. exact (interp_subst g' wt s 0 x' γ). }
 assert (eA1 : interp g' wt γ A ≡ interp g' wt γ' A).
 { refine (interp_closed g' wt 0 A γ γ' _ (mvp_wfu_wfm 0 A hwA) _).
   intros i hi. destruct (Nat.nlt_0_r _ hi). }
 exact (transp2S (fun X Y => X ∈ Y) (sym ex1) (sym eA1) hm).
Qed.

(** The oracle of the β-field check ([mvp_beta_xokw]): the closed oracle,
    or the open one at a leaf. *)
Lemma tau_xokw_mem_mt ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms X γ x A :
  (mvp_is_app X = true -> forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_beta_xokw ue rest doms X x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof.
 intros hD. rw /mvp_beta_xokw.
 destruct (mvp_xokb ue rest x A) eqn:e1; [intros _; exact (tau_xok_mem_mt ue hue ut γ x A e1)|].
 destruct (mvp_is_app X) eqn:e2; [|discriminate].
 exact (tau_xoko_mem_mt ue hue ut doms γ x A (hD eq_refl)).
Qed.
(** Run 16 (table): the reduction oracle of the copy-field table is sound as
    an equality of denotations in the target environment read through τ.  The
    certificate is replayed in [Σr] under the hole binder ([mvp_nred_sound]),
    read in the model [g0] of [Σr], and moved to [g'] through target
    freeness; the hole is filled by a small value ([hX]). *)
Lemma tau_nok_sound_r16_mt
  (hX : forall j b γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w b.(ind_sort))
  γ t t' : mvp_nokb rest tg md t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof.
 rw /mvp_nokb. destruct (mvp_ftcert t) as [c|]; [|discriminate]. intros h.
 destruct (mvp_tbl_redb_inv _ _ _ _ _ _ h) as (j & b & t0 & t0' & hb & hp & -> & -> & c1 & cu & cu' & hi & hs & [T hT] & hr).
 set (H := mvp_hole_ref tg md 0 j).
 have ht : (Σr, φ) ;;; [mvp_hole_decl b.(ind_sort)] |- t0 : T.
 { exact (mvp_infer_xa_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) [] _ _ _ hs localenv_nil hT). }
 have hconv : convSpec0 typing (Σr, φ) [mvp_hole_decl b.(ind_sort)] t0 t0' T.
 { exact (NestedMvpNorm.mvp_nred_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) (Σr, φ) wfr (fun _ _ e => e) c _ _ _ _ ht hr). }
 have ht' : (Σr, φ) ;;; [mvp_hole_decl b.(ind_sort)] |- t0' : T.
 { exact (NestedMvpNorm.mvp_nred_typed (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) (Σr, φ) wfr (fun _ _ e => e) c _ _ _ _ ht hr). }
 destruct (realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl) as [snd0 conv0].
 have hw := (snd0 _ t0 _ ht).1. have hw' := (snd0 _ t0' _ ht').1.
 have f1 : wfm (fun c => negb (tg == c)) 1 t0.
 { refine (wfm_impl _ _ 1 t0 _ hw). intros c0 hc. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc (eq_sym e)). }
 have f1' : wfm (fun c => negb (tg == c)) 1 t0'.
 { refine (wfm_impl _ _ 1 t0' _ hw'). intros c0 hc. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc (eq_sym e)). }
 have tf1 : tau_free tg 1 t0 = true.
 { unfold tau_free. refine (wfm_impl _ _ 1 t0 _ hw). intros c0 hc. destruct (eqb_spec c0 tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc e). }
 have tf1' : tau_free tg 1 t0' = true.
 { unfold tau_free. refine (wfm_impl _ _ 1 t0' _ hw'). intros c0 hc. destruct (eqb_spec c0 tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc e). }
 change (subst [H] 0 t0) with (t0 {0 := H}). change (subst [H] 0 t0') with (t0' {0 := H}).
 refine (trans (interp_subst0 g' w H t0 γ) _). refine (trans _ (sym (interp_subst0 g' w H t0' γ))).
 set (X := interp g' w γ H).
 refine (trans (tau_free_interp gt tg mt caps [] v 1 t0 _ tf1) _).
 refine (trans _ (sym (tau_free_interp gt tg mt caps [] v 1 t0' _ tf1'))).
 have e0 := interp_subst_instance gt v [] t0 (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] t0 cu) in e0.
 have e0' := interp_subst_instance gt v [] t0' (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] t0' cu') in e0'.
 refine (trans (sym e0) (trans _ e0')).
 refine (trans (sym (interp_genv g0 gt v 1 t0 (scons X γ) _ f1 (sndS tgof))) _).
 refine (trans _ (interp_genv g0 gt v 1 t0' (scons X γ) _ f1' (sndS tgof))).
 destruct (conv0 _ _ _ _ hconv) as [hc].
 assert (eS : interp g0 v γ (tSort b.(ind_sort)) ≡ interp g0 w γ (tSort b.(ind_sort))).
 { have e := interp_subst_instance g0 v [] (tSort b.(ind_sort)) γ hg0.
   rw (PCUICUnivSubst.closedu_subst_instance [] _ (mvp_sort_free_closedu 0 _ hs)) in e. exact e. }
 assert (hsat : sat_ctx g0 v (scons X γ) [mvp_hole_decl b.(ind_sort)]).
 { cbn [sat_ctx mvp_hole_decl decl_type decl_body vass].
   refine (mkAndS ttS (mkAndS _ ttS)).
   exact (transpS (fun Y => X ∈ Y) (sym eS) (hX j b γ hp hb)). }
 exact (sndS (hc v (scons X γ) valid hsat)).
Qed.

(** Run 17 (M3a): two syntactic facts of the domain fragment [mvp_wfct]. *)
Lemma tau_wfct_wfm_mt (P : kername -> bool) k t : (forall c, c <> tg -> P c) -> mvp_wfct tg k t -> wfm P k t.
Proof.
 intros hP. induction t using PCUICInduction.term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h.
 - move/andP: h => [h1 h2]. apply/andP; split; auto.
 - apply hP. intros e. by rw e eqb_refl in h.
 - move/andP: h => [hn ha]. apply/andP; split.
   + apply hP. intros e. by rw e eqb_refl in hn.
   + match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in ha |- *; [reflexivity|].
     move/andP: ha => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Lemma tau_wfct_wfc_mt k t : mvp_wfct tg k t -> mvp_wfc k t.
Proof.
 induction t using PCUICInduction.term_forall_list_ind in k |- *; cbn; intros h; try discriminate h; try exact h; try reflexivity.
 - move/andP: h => [h1 h2]. apply/andP; split; auto.
 - move/andP: h => [_ ha].
   match goal with hA : All _ _ |- _ => induction hA as [|x l hx hA IH] end; cbn in ha |- *; [reflexivity|].
   move/andP: ha => [h1 h2]. apply/andP; split; [exact (hx k h1)|exact (IH h2)].
Qed.

Lemma tau_ne_tg_mt (c : kername) : c <> tg -> negb (c == tg).
Proof. intros hc. destruct (c == tg) eqn:e; [|reflexivity]. exfalso. apply hc. exact (eqb_eq _ _ e). Qed.

(** The untrusted domain context is satisfied by an environment inhabiting
    its (closed) entries. *)
Lemma tau_dctx_sat_mt γ Dl : (forall i B ρ, nth_error Dl i = Some B -> γ i ∈ interp g0 v ρ B) ->
  sat_ctx g0 v γ (mvp_dctx rest Dl).
Proof.
 induction Dl as [|B Dl IH] in γ |- *; intros h; cbn [mvp_dctx]; [exact ttS|].
 destruct (mvp_infer_l _ _ _ _ B) as [[]|].
 all: refine (mkAndS (IH (fun n => γ (S n)) (fun i B' ρ hn => h (S i) B' ρ hn)) (mkAndS (h 0 B _ eq_refl) ttS)).
Qed.

(** A closed entry of the replay prefix, inhabited in the target model read
    through τ, is inhabited in the model [g0] of [Σr]. *)
Lemma tau_dom_g0_mt Dl i B ρ γ : nth_error (mvp_dpre tg Dl) i = Some B ->
  (forall i B, nth_error Dl i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  γ i ∈ interp g0 v ρ B.
Proof.
 intros hn mem. destruct (mvp_dpre_nth tg Dl i B hn) as [hD hok]. apply andb_prop in hok as [hwf hcu].
 have m0 := mem i B hD (tau_wfct_wfc_mt 0 B hwf).
 have tf : tau_free tg 0 B = true.
 { apply (tau_wfct_wfm_mt _ 0 B); [|exact hwf]. intros c hne. by destruct (eqb_spec c tg). }
 have f : wfm (fun c => negb (tg == c)) 0 B.
 { apply (tau_wfct_wfm_mt _ 0 B); [|exact hwf]. intros c hne. destruct (eqb_spec tg c) as [e|]; [exfalso; exact (hne (eq_sym e))|reflexivity]. }
 have e1 := tau_free_interp gt tg mt caps [] v 0 B junk tf.
 have e2 := interp_subst_instance gt v [] B junk (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] B hcu) in e2.
 have e3 := interp_genv g0 gt v 0 B junk _ f (sndS tgof).
 have e4 := interp_closed g0 v 0 B junk ρ _ f (fun n hn => match Nat.nlt_0_r n hn with end).
 exact (transpS (fun Y => γ i ∈ Y) (trans e1 (trans (sym e2) (trans (sym e3) e4))) m0).
Qed.

(** Run 17 (M3a): the oracle read by the certificate, with the domain
    entries of the earlier fields: the run 16 replay ([tau_nok_sound_r16_mt])
    or the replay under the untrusted context of the closed prefix of the
    entries, which the environment satisfies ([tau_dctx_sat_mt]). *)
Lemma tau_nok_sound_r17_mt
  (hX : forall j b γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w b.(ind_sort))
  Dl γ t t' : (forall i B, nth_error Dl i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  mvp_nokdb_r17 rest tg md Dl t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof.
 intros mem. rw /mvp_nokdb_r17. destruct (mvp_ftcert t) as [c|] eqn:ec; [|discriminate].
 intros h. apply orb_prop in h as [h|h].
 { apply (tau_nok_sound_r16_mt hX). by rw /mvp_nokb ec. }
 destruct (mvp_tbl_dredb_inv _ _ _ _ _ _ _ h) as (j & b & t0 & t0' & hb & hp & -> & -> & cu & cu' & hi & hs & hwc & [T hT] & hr).
 set (H := mvp_hole_ref tg md 0 j).
 set (Γd := mvp_dctx rest (mvp_dpre tg Dl)).
 have wfd : wf_local (Σr, φ) Γd.
 { have w0 := mvp_wfctx_l_sound (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) (fun _ => eq_refl)
     (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) [] Γd localenv_nil hwc.
   by rw app_context_nil_l in w0. }
 have ht : (Σr, φ) ;;; (Γd ,, mvp_hole_decl b.(ind_sort)) |- t0 : T.
 { exact (mvp_infer_xa_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) Γd _ _ _ hs wfd hT). }
 have hconv : convSpec0 typing (Σr, φ) (Γd ,, mvp_hole_decl b.(ind_sort)) t0 t0' T.
 { exact (NestedMvpNorm.mvp_nred_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) (Σr, φ) wfr (fun _ _ e => e) c _ _ _ _ ht hr). }
 have ht' : (Σr, φ) ;;; (Γd ,, mvp_hole_decl b.(ind_sort)) |- t0' : T.
 { exact (NestedMvpNorm.mvp_nred_typed (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) (Σr, φ) wfr (fun _ _ e => e) c _ _ _ _ ht hr). }
 destruct (realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl) as [snd0 conv0].
 have hw := (snd0 _ t0 _ ht).1. have hw' := (snd0 _ t0' _ ht').1.
 have f1 : wfm (fun c => negb (tg == c)) (S #|Γd|) t0.
 { refine (wfm_impl _ _ (S #|Γd|) t0 _ hw). intros c0 hc. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc (eq_sym e)). }
 have f1' : wfm (fun c => negb (tg == c)) (S #|Γd|) t0'.
 { refine (wfm_impl _ _ (S #|Γd|) t0' _ hw'). intros c0 hc. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc (eq_sym e)). }
 have tf1 : tau_free tg (S #|Γd|) t0 = true.
 { unfold tau_free. refine (wfm_impl _ _ (S #|Γd|) t0 _ hw). intros c0 hc. destruct (eqb_spec c0 tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc e). }
 have tf1' : tau_free tg (S #|Γd|) t0' = true.
 { unfold tau_free. refine (wfm_impl _ _ (S #|Γd|) t0' _ hw'). intros c0 hc. destruct (eqb_spec c0 tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc e). }
 change (subst [H] 0 t0) with (t0 {0 := H}). change (subst [H] 0 t0') with (t0' {0 := H}).
 refine (trans (interp_subst0 g' w H t0 γ) _). refine (trans _ (sym (interp_subst0 g' w H t0' γ))).
 set (X := interp g' w γ H).
 refine (trans (tau_free_interp gt tg mt caps [] v (S #|Γd|) t0 _ tf1) _).
 refine (trans _ (sym (tau_free_interp gt tg mt caps [] v (S #|Γd|) t0' _ tf1'))).
 have e0 := interp_subst_instance gt v [] t0 (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] t0 cu) in e0.
 have e0' := interp_subst_instance gt v [] t0' (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] t0' cu') in e0'.
 refine (trans (sym e0) (trans _ e0')).
 refine (trans (sym (interp_genv g0 gt v (S #|Γd|) t0 (scons X γ) _ f1 (sndS tgof))) _).
 refine (trans _ (interp_genv g0 gt v (S #|Γd|) t0' (scons X γ) _ f1' (sndS tgof))).
 destruct (conv0 _ _ _ _ hconv) as [hc].
 assert (eS : interp g0 v γ (tSort b.(ind_sort)) ≡ interp g0 w γ (tSort b.(ind_sort))).
 { have e := interp_subst_instance g0 v [] (tSort b.(ind_sort)) γ hg0.
   rw (PCUICUnivSubst.closedu_subst_instance [] _ (mvp_sort_free_closedu 0 _ hs)) in e. exact e. }
 assert (hsat : sat_ctx g0 v (scons X γ) (Γd ,, mvp_hole_decl b.(ind_sort))).
 { refine (mkAndS (tau_dctx_sat_mt γ (mvp_dpre tg Dl) (fun i B ρ hn => tau_dom_g0_mt Dl i B ρ γ hn mem)) (mkAndS _ ttS)).
   cbn [mvp_hole_decl decl_type vass].
   exact (transpS (fun Y => X ∈ Y) (sym eS) (hX j b γ hp hb)). }
 exact (sndS (hc v (scons X γ) valid hsat)).
Qed.

(** Run 18 (M3b): the domain context extended by a tail; the closed
    entries do not read the environment past the head. *)
Lemma tau_dctx_sat_app_mt γ Dl Γt : sat_ctx g0 v (fun n => γ (#|Dl| + n)) Γt ->
  (forall i B ρ, nth_error Dl i = Some B -> γ i ∈ interp g0 v ρ B) ->
  sat_ctx g0 v γ (mvp_dctx rest Dl ++ Γt).
Proof.
 induction Dl as [|B Dl IH] in γ |- *; intros ht h; cbn [mvp_dctx]; [exact ht|].
 destruct (mvp_infer_l _ _ _ _ B) as [[]|]; cbn [app].
 all: refine (mkAndS (IH (fun n => γ (S n)) ht (fun i B' ρ hn => h (S i) B' ρ hn)) (mkAndS (h 0 B _ eq_refl) ttS)).
Qed.

(** Run 18 (M3b): the oracle with the replay under the block parameters.
    Past the domain entries the environment is a parameter environment [P]
    which satisfies the parameters in [g0] ([hPs]) and at which the direct
    hole reference is small ([hXP]). *)
Lemma tau_nok_sound_mt
  (hX : forall j b γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w b.(ind_sort))
  (P : nat -> ZFSet)
  (hXP : forall n j b γ, (forall i, γ (n + i) ≡ P i) -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md n j) ∈ interp_sort w b.(ind_sort))
  (hPs : forall γ, forallb is_assumption md.(ind_params) -> forallb (fun d => closedu 0 d.(decl_type)) md.(ind_params) ->
     (forall i, γ i ≡ P i) -> sat_ctx gt v γ md.(ind_params))
  Dl γ t t' : (forall i B, nth_error Dl i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  (forall i, γ (#|Dl| + i) ≡ P i) ->
  mvp_nokdb rest tg md Dl t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof.
 intros mem hP. rw mvp_nokdb_orb. destruct (mvp_ftcert t) as [c|] eqn:ec; [|discriminate].
 intros h. apply orb_prop in h as [h|hd].
 { apply (tau_nok_sound_r17_mt hX Dl γ t t' mem). by rw /mvp_nokdb_r17 ec. }
 apply andb_prop in hd as [_ hd].
 destruct (mvp_tbl_dpredb_inv _ _ _ _ _ _ _ hd) as (j & b & t0 & t0' & hb & hl & -> & -> & cu & cu' & hi & hs & ha & hcu & hwc & [T hT] & hr).
 set (H := mvp_hole_ref tg md #|Dl| j).
 set (Γd := md.(ind_params) ,,, mvp_dctx rest (mvp_dpre tg Dl)).
 have wfd : wf_local (Σr, φ) Γd.
 { have w0 := mvp_wfctx_l_sound (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) (fun _ => eq_refl)
     (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) [] Γd localenv_nil hwc.
   by rw app_context_nil_l in w0. }
 have ht : (Σr, φ) ;;; (Γd ,, mvp_hole_decl b.(ind_sort)) |- t0 : T.
 { exact (mvp_infer_xa_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) Γd _ _ _ hs wfd hT). }
 have hconv : convSpec0 typing (Σr, φ) (Γd ,, mvp_hole_decl b.(ind_sort)) t0 t0' T.
 { exact (NestedMvpNorm.mvp_nred_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) (Σr, φ) wfr (fun _ _ e => e) c _ _ _ _ ht hr). }
 have ht' : (Σr, φ) ;;; (Γd ,, mvp_hole_decl b.(ind_sort)) |- t0' : T.
 { exact (NestedMvpNorm.mvp_nred_typed (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) (Σr, φ) wfr (fun _ _ e => e) c _ _ _ _ ht hr). }
 destruct (realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl) as [snd0 conv0].
 have hw := (snd0 _ t0 _ ht).1. have hw' := (snd0 _ t0' _ ht').1.
 have f1 : wfm (fun c => negb (tg == c)) (S #|Γd|) t0.
 { refine (wfm_impl _ _ (S #|Γd|) t0 _ hw). intros c0 hc. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc (eq_sym e)). }
 have f1' : wfm (fun c => negb (tg == c)) (S #|Γd|) t0'.
 { refine (wfm_impl _ _ (S #|Γd|) t0' _ hw'). intros c0 hc. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc (eq_sym e)). }
 have tf1 : tau_free tg (S #|Γd|) t0 = true.
 { unfold tau_free. refine (wfm_impl _ _ (S #|Γd|) t0 _ hw). intros c0 hc. destruct (eqb_spec c0 tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc e). }
 have tf1' : tau_free tg (S #|Γd|) t0' = true.
 { unfold tau_free. refine (wfm_impl _ _ (S #|Γd|) t0' _ hw'). intros c0 hc. destruct (eqb_spec c0 tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc e). }
 change (subst [H] 0 t0) with (t0 {0 := H}). change (subst [H] 0 t0') with (t0' {0 := H}).
 refine (trans (interp_subst0 g' w H t0 γ) _). refine (trans _ (sym (interp_subst0 g' w H t0' γ))).
 set (X := interp g' w γ H).
 refine (trans (tau_free_interp gt tg mt caps [] v (S #|Γd|) t0 _ tf1) _).
 refine (trans _ (sym (tau_free_interp gt tg mt caps [] v (S #|Γd|) t0' _ tf1'))).
 have e0 := interp_subst_instance gt v [] t0 (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] t0 cu) in e0.
 have e0' := interp_subst_instance gt v [] t0' (scons X γ) (rm_ok _ _ modeled).
 rw (PCUICUnivSubst.closedu_subst_instance [] t0' cu') in e0'.
 refine (trans (sym e0) (trans _ e0')).
 refine (trans (sym (interp_genv g0 gt v (S #|Γd|) t0 (scons X γ) _ f1 (sndS tgof))) _).
 refine (trans _ (interp_genv g0 gt v (S #|Γd|) t0' (scons X γ) _ f1' (sndS tgof))).
 destruct (conv0 _ _ _ _ hconv) as [hc].
 assert (eS : interp g0 v γ (tSort b.(ind_sort)) ≡ interp g0 w γ (tSort b.(ind_sort))).
 { have e := interp_subst_instance g0 v [] (tSort b.(ind_sort)) γ hg0.
   rw (PCUICUnivSubst.closedu_subst_instance [] _ (mvp_sort_free_closedu 0 _ hs)) in e. exact e. }
 assert (hsat : sat_ctx g0 v (scons X γ) (Γd ,, mvp_hole_decl b.(ind_sort))).
 { assert (hP' : forall i, γ (#|mvp_dpre tg Dl| + i) ≡ P i) by (rw hl; exact hP).
   have wfp : wf_local (Σr, φ) md.(ind_params) := (All_local_env_app_inv wfd).1.
   have tcl := wfl_tclosed (Σr, φ) g0 snd0 _ wfp.
   have tcl' : tclosed (fun c => negb (tg == c)) 0 (List.rev md.(ind_params)).
   { refine (tclosed_impl _ _ 0 _ _ tcl). intros c0 hc0. destruct (eqb_spec tg c0) as [e|]; [|reflexivity].
     exfalso. exact (declared_name_fresh univs retro tg rest c0 ftg hc0 (eq_sym e)). }
   refine (mkAndS (tau_dctx_sat_app_mt γ (mvp_dpre tg Dl) md.(ind_params)
     (sat_ctx_genv _ gt g0 v _ _ (genv_agree_sym _ _ _ (sndS tgof)) tcl' (hPs _ ha hcu hP')) (fun i B ρ hn => tau_dom_g0_mt Dl i B ρ γ hn mem)) (mkAndS _ ttS)).
   cbn [mvp_hole_decl decl_type vass].
   exact (transpS (fun Y => X ∈ Y) (sym eS) (hXP #|Dl| j b γ hP hb)). }
 exact (sndS (hc v (scons X γ) valid hsat)).
Qed.


(** Run 143: the key-argument chain ([tau_hole_of_mb] .. [tau_key_args_of_capb]),
    for any target block [mt] with the layout of the compiled one: the
    parameter count, the parameters, the instance and the original bodies
    (up to their sort). *)
Section TArgsMt.
Context (tau_target_npars_mt : mt.(ind_npars) = np)
  (tau_mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (tau_mt_inst : forall i args, tInd i (abstract_instance mt.(ind_universes)) args = tInd i (mvp_instance md) args)
  (tau_mt_bf : nat -> one_inductive_body -> one_inductive_body)
  (tau_mt_body : forall j b, nth_error md.(ind_bodies) j = Some b -> nth_error mt.(ind_bodies) j = Some (tau_mt_bf j b))
  (tau_mt_sort : forall j b, (tau_mt_bf j b).(ind_sort) = b.(ind_sort)).



(** The hole of an accepted opaque-key argument is target-free outside the
    hole variable. *)
Lemma tau_hole_inv_mt m ui a p : mvp_hole_arg_mb rest tg md m ui a p = true ->
  exists j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md m j] 0 a0 /\
    tau_free tg 1 a0 = true.
Proof.
 intros hh.
 destruct (mvp_hole_arg_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c1 & cu & hi & hs & cT & cuT & hck).
 have ht : (Σr, φ) ;;; [mvp_hole_decl b.(ind_sort)] |- a0 : lift0 1 (subst_instance ui p.(decl_type)).
 { exact (mvp_check_x_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) [] _ _ _ hs localenv_nil hck). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a0 _ ht).1 as hw.
 exists j, b, a0. split; [exact hb|split; [reflexivity|]].
 unfold tau_free. refine (wfm_impl _ _ 1 a0 _ hw).
 intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
 exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

(** A target-free hole filled at [k] can only produce a target reference
    by being the hole itself. *)
Lemma tau_subst_ind_hole_mt k H a0 ind u args : tau_free tg (S k) a0 = true ->
  subst [H] k a0 = tInd ind u args -> ind.(inductive_mind) = tg -> lift0 k H = tInd ind u args.
Proof.
 destruct a0; cbn; try discriminate.
 - intros _. destruct (Nat.leb_spec k n); [|discriminate].
   destruct (n - k) as [|[|]]; cbn; [|discriminate|discriminate]. intros e _. exact e.
 - intros hf [= -> _ _] e. move: hf. rw e eqb_refl. discriminate.
Qed.

(** An accepted opaque-key argument is not a reference to a copy, nor a
    lambda over one (copies come after the original bodies). *)
Lemma tau_hole_not_copy_mt m ui a p J u args : mvp_hole_arg_mb rest tg md m ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_inv_mt m ui _ p hh) as (j & b & a0 & hb & ea & hf).
 have e := tau_subst_ind_hole_mt 0 _ a0 _ _ _ hf (eq_sym ea) eq_refl.
 rw lift0_id /mvp_hole_ref in e. injection e as ej _ _.
 apply nth_error_Some_length in hb. lia.
Qed.

Lemma tau_hole_not_lamcopy_mt m ui a p na sA sS A B J u args : mvp_hole_arg_mb rest tg md m ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_inv_mt m ui _ p hh) as (j & b & a0 & hb & ea & hf).
 destruct a0; cbn in ea; try discriminate.
 - destruct n as [|[|n]]; cbn in ea; try discriminate.
 - injection ea as _ _ _ _ _ ea. move: hf. cbn. move=> /andP [_ hf].
   have e := tau_subst_ind_hole_mt 1 _ a0_3 _ _ _ hf (eq_sym ea) eq_refl.
   rw /mvp_hole_ref in e. cbn in e. injection e as ej _ _.
   apply nth_error_Some_length in hb. lia.
Qed.

Lemma tau_hole_of_mb_mt m ui a p : mvp_hole_arg_mb rest tg md m ui a p = true ->
  tau_hole_arg Σt tg mt φ m ui a p.
Proof.
 intros hh.
 destruct (mvp_hole_arg_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & c1 & cu & hi & hs & cT & cuT & hck).
 have ht : (Σr, φ) ;;; [mvp_hole_decl b.(ind_sort)] |- a0 : lift0 1 (subst_instance ui p.(decl_type)).
 { exact (mvp_check_x_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) [] _ _ _ hs localenv_nil hck). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a0 _ ht).1 as hw.
 exists j. eexists. exists a0.
 refine (conj _ (conj (tau_mt_body j b hb) _)).
 { rw /mvp_hole_ref tau_target_npars_mt tau_mt_inst. reflexivity. }
 rw ?tau_mt_sort.
 refine (conj cu (conj (mvp_sort_free_closedu 0 _ hs) (conj _ _))).
 - unfold tau_free. refine (wfm_impl _ _ 1 a0 _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
 - constructor.
   exact (PCUICWeakeningEnvTyp.weakening_env_typing_lookup
     (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σr, φ) _ _ _ ht Σt tau_lookup_agree_mt).
Qed.


(** Run 18 (M3b): the parameter-open hole arm.  Its context is well formed
    in [Σr] and [a0] is typed under it and the hole. *)
Lemma tau_hole_p_typed_mt capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  exists j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md #|capsk| j] 0 a0 /\
    closedu 0 a0 /\ mvp_sort_free b.(ind_sort) /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg (S #|mvp_hole_pctx md capsk|) a0 = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 (subst_instance ui p.(decl_type)) ∥.
Proof.
 intros hh.
 destruct (mvp_hole_arg_p_mb_inv _ _ _ _ _ _ _ hh) as (j & b & a0 & hb & -> & cu & hi & hs & cT & cuT & hinf & ha & hcu & hwc & hck).
 set (Γ := mvp_hole_pctx md capsk) in *.
 have wfΓ : wf_local (Σr, φ) Γ.
 { have w0 := mvp_wfctx_l_sound (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) (fun _ => eq_refl)
     (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) [] Γ localenv_nil hwc.
   by rw app_context_nil_l in w0. }
 have ht : (Σr, φ) ;;; Γ ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 (subst_instance ui p.(decl_type)).
 { exact (mvp_check_x_hole_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (Σr, φ) wfr (lookup_global rest) (fun _ => eq_refl) Γ _ _ _ hs wfΓ hck). }
 destruct (mvp_infer_xa _ _ _ [] _) as [T0|] eqn:hT0; [|discriminate].
 have hT : (Σr, φ) ;;; [] |- subst_instance ui p.(decl_type) : T0.
 { exact (mvp_infer_xa_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) wfr (fun _ => eq_refl) (fun ud u h => mvp_mono_inst_sound _ ud u h)
     (fun s h => mvp_sort_free_wf_sort _ s h) _ [] _ hT0 localenv_nil). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a0 _ ht).1 as hw.
 exists j, b, a0. repeat split; try assumption.
 - exact (tau_free_of_typing_mt _ _ hT).
 - unfold tau_free. refine (wfm_impl _ _ _ a0 _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_hole_p_inv_mt capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  exists j b a0 K, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md #|capsk| j] 0 a0 /\
    tau_free tg K a0 = true.
Proof.
 intros hh. destruct (tau_hole_p_typed_mt capsk ui a p hh) as (j & b & a0 & hb & ea & _ & _ & _ & _ & _ & _ & hf & _).
 by exists j, b, a0, (S #|mvp_hole_pctx md capsk|).
Qed.

(** [tau_subst_ind_hole_mt] at any closedness level. *)
Lemma tau_subst_ind_hole_g_mt K k H a0 ind u args : tau_free tg K a0 = true ->
  subst [H] k a0 = tInd ind u args -> ind.(inductive_mind) = tg -> lift0 k H = tInd ind u args.
Proof.
 destruct a0; cbn; try discriminate.
 - intros _. destruct (Nat.leb_spec k n); [|discriminate].
   destruct (n - k) as [|[|]]; cbn; [|discriminate|discriminate]. intros e _. exact e.
 - intros hf [= -> _ _] e. move: hf. rw e eqb_refl. discriminate.
Qed.

Lemma tau_hole_p_not_copy_mt capsk ui a p J u args : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_p_inv_mt capsk ui _ p hh) as (j & b & a0 & K & hb & ea & hf).
 have e := tau_subst_ind_hole_g_mt K 0 _ a0 _ _ _ hf (eq_sym ea) eq_refl.
 rw lift0_id /mvp_hole_ref in e. injection e as ej _ _.
 apply nth_error_Some_length in hb. lia.
Qed.

Lemma tau_hole_p_not_lamcopy_mt capsk ui a p na sA sS A B J u args : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh hJ ->. destruct (tau_hole_p_inv_mt capsk ui _ p hh) as (j & b & a0 & K & hb & ea & hf).
 destruct a0; cbn in ea; try discriminate.
 - destruct n as [|[|n]]; cbn in ea; try discriminate.
 - injection ea as _ _ _ _ _ ea. move: hf. cbn. move=> /andP [_ hf].
   have e := tau_subst_ind_hole_g_mt _ 1 _ a0_3 _ _ _ hf (eq_sym ea) eq_refl.
   rw /mvp_hole_ref in e. cbn in e. injection e as ej _ _.
   apply nth_error_Some_length in hb. lia.
Qed.

(** Run 21 (ruling 3): the open arm.  Its context is well formed in [Σr]
    and the argument is typed under it, so it does not mention [tg]. *)
Lemma tau_open_typed_mt capsk ui a p : mvp_open_arg_mb rest md capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros hh.
 destruct (mvp_open_arg_mb_inv rest md capsk ui a p hh) as (cu & cT & cuT & hinf & ha & hcu & hwc & hck).
 set (Γ := mvp_hole_pctx md capsk) in *.
 have wfΓ : wf_local (Σr, φ) Γ.
 { have w0 := mvp_wfctx_l_sound (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) (fun _ => eq_refl)
     (fun ud u h => mvp_mono_inst_sound _ ud u h) (fun s h => mvp_sort_free_wf_sort _ s h) [] Γ localenv_nil hwc.
   by rw app_context_nil_l in w0. }
 have ht : (Σr, φ) ;;; Γ |- a : subst_instance ui p.(decl_type).
 { exact (mvp_check_x_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) wfr (fun _ => eq_refl) (fun ud u h => mvp_mono_inst_sound _ ud u h)
     (fun s h => mvp_sort_free_wf_sort _ s h) Γ _ _ hck wfΓ). }
 destruct (mvp_infer_xa _ _ _ [] _) as [T0|] eqn:hT0; [|discriminate].
 have hT : (Σr, φ) ;;; [] |- subst_instance ui p.(decl_type) : T0.
 { exact (mvp_infer_xa_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct))
     (lookup_global rest) mvp_mono_inst mvp_sort_free (Σr, φ) wfr (fun _ => eq_refl) (fun ud u h => mvp_mono_inst_sound _ ud u h)
     (fun s h => mvp_sort_free_wf_sort _ s h) _ [] _ hT0 localenv_nil). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a _ ht).1 as hw.
 repeat split; try assumption.
 - exact (tau_free_of_typing_mt _ _ hT).
 - unfold tau_free. refine (wfm_impl _ _ _ a _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_open_not_copy_mt capsk ui a p J u args : mvp_open_arg_mb rest md capsk ui a p = true ->
  a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh ->. destruct (tau_open_typed_mt capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. discriminate.
Qed.

Lemma tau_open_not_lamcopy_mt capsk ui a p na sA sS A B J u args : mvp_open_arg_mb rest md capsk ui a p = true ->
  a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh ->. destruct (tau_open_typed_mt capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. by rw !andb_false_r.
Qed.

(** Run 35 (N3): the open arm at the lift-aware inference
    ([mvp_open_arg_ib]) gives the same facts as the run 21 arm: the
    context of parameters and captures is well formed in [Σr]
    ([mvp_ctx_check_cv_sound]), the parameter type is a type in the empty
    context and the argument is typed under the context, up to the
    copy-side oracle, which is sound in [Σr].  Nothing is asked of the
    model beyond the typing derivation. *)
Lemma tau_open_g_typed_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (cv : context -> Sort.t -> term -> term -> bool)
    (hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) cv) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_spec ue rest md cv b capsk ui a p ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros (L & s & (eL & cu & cT & cuT & ha & hcu & hlv & hwc & hinf & hck)).
 set (Γ := mvp_hole_pctx md capsk) in *.
 set (T := subst_instance ui p.(decl_type)) in *.
 have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
 { have hh' := hue. rw eL in hh'. intros l hl. apply LevelSet.union_spec. right. exact (hh' l hl). }
 destruct (mvp_levels_xpb_wf (Σr, φ) L b hb a T Γ hL hlv) as (hwa & hwT & huΓ).
 have wfΓ : wf_local (Σr, φ) Γ.
 { have w0 := NestedMvpCvLead.mvp_ctx_check_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs [] Γ hwc localenv_nil huΓ.
   move: w0. rw app_context_nil_l. exact id. }
 have hT : (Σr, φ) ;;; [] |- T : tSort s.
 { exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
     T [] _ hinf localenv_nil hwT). }
 have hTΓ : (Σr, φ) ;;; Γ |- T : tSort s.
 { exact (PCUICWeakeningTyp.weaken_ctx (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σ := (Σr, φ)) (wfΣ := wfr) (Γ := []) Γ wfΓ hT). }
 have ht : (Σr, φ) ;;; Γ |- a : T.
 { move: hck. rw /NestedMvpConv.mvp_check_cvi.
   destruct (NestedMvpConv.mvp_infer_cv (lookup_global rest) mvp_poly_inst cv Γ a) as [T0|] eqn:hia; [|discriminate].
   intros hc.
   have ta : (Σr, φ) ;;; Γ |- a : T0.
   { exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
       a _ _ hia wfΓ hwa). }
   exact (NestedMvpConv.mvp_cmp_cv_sound (Σr, φ) _ hcvs _ s a T0 T hc wfΓ ta hTΓ). }
 pose proof ((realized_sound_in Σr g0 φ Σr modeled0 wfr eq_refl).1 _ a _ ht).1 as hw.
 repeat split; try assumption.
 - exact (tau_free_of_typing_mt _ _ hT).
 - unfold tau_free. refine (wfm_impl _ _ _ a _ hw).
   intros c hc. destruct (eqb_spec c tg) as [e|]; [|reflexivity].
   exfalso. exact (declared_name_fresh univs retro tg rest c ftg hc e).
Qed.

Lemma tau_open_i_typed_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_wb ue rest md b capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros hh.
 have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (NestedMvpCvLead.mvp_copy_cv rest).
 { exact (NestedMvpConv.mvp_cv_ext_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
 exact (tau_open_g_typed_mt ue hue _ hcvs b hb capsk ui a p (mvp_open_arg_wb_spec ue rest md b capsk ui a p hh)).
Qed.

(** Run 45 (D2, step (d)): the open arm at the extended oracle
    [mvp_copy_dv] ([mvp_open_arg_db]) gives the same facts; the oracle is
    sound in [Σr] ([mvp_cv_d2_sound]). *)
Lemma tau_open_d_typed_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_db ue rest md b capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof.
 intros hh.
 have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (mvp_copy_dv rest).
 { exact (NestedMvpConvD.mvp_cv_d2_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
     (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
     (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
 exact (tau_open_g_typed_mt ue hue _ hcvs b hb capsk ui a p (mvp_open_arg_db_inv ue rest md b capsk ui a p hh)).
Qed.

Lemma tau_open_d_not_copy_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p J u args :
  mvp_open_arg_db ue rest md b capsk ui a p = true -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh ->. destruct (tau_open_d_typed_mt ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. discriminate.
Qed.

Lemma tau_open_d_not_lamcopy_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p na sA sS A B J u args :
  mvp_open_arg_db ue rest md b capsk ui a p = true -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh ->. destruct (tau_open_d_typed_mt ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. by rw !andb_false_r.
Qed.

Lemma tau_open_i_not_copy_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p J u args :
  mvp_open_arg_wb ue rest md b capsk ui a p = true -> a = tInd (mkInd tg J) u args -> False.
Proof.
 intros hh ->. destruct (tau_open_i_typed_mt ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. discriminate.
Qed.

Lemma tau_open_i_not_lamcopy_mt ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p na sA sS A B J u args :
  mvp_open_arg_wb ue rest md b capsk ui a p = true -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 intros hh ->. destruct (tau_open_i_typed_mt ue hue b hb capsk ui _ p hh) as (_ & _ & _ & _ & _ & hf & _).
 move: hf. rw /tau_free /=. rw eqb_refl. by rw !andb_false_r.
Qed.

Lemma tau_hole_x_not_copy_mt capsk ui a p J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof.
 rw mvp_hole_x_mb_orb. move/orP => [h|h].
 - exact (tau_hole_not_copy_mt _ _ _ _ _ _ _ h).
 - move/andP: h => [_ /orP [h|/andP [_ h]]].
  + exact (tau_hole_p_not_copy_mt _ _ _ _ _ _ _ h).
  + intros _. exact (tau_open_not_copy_mt _ _ _ _ _ _ _ h).
Qed.

Lemma tau_hole_x_not_lamcopy_mt capsk ui a p na sA sS A B J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof.
 rw mvp_hole_x_mb_orb. move/orP => [h|h].
 - exact (tau_hole_not_lamcopy_mt _ _ _ _ _ _ _ _ _ _ _ _ h).
 - move/andP: h => [_ /orP [h|/andP [_ h]]].
  + exact (tau_hole_p_not_lamcopy_mt _ _ _ _ _ _ _ _ _ _ _ _ h).
  + intros _. exact (tau_open_not_lamcopy_mt _ _ _ _ _ _ _ _ _ _ _ _ h).
Qed.

Lemma tau_params_context_mt : forallb is_assumption md.(ind_params) ->
  nested_binders_context (mvp_params md) = md.(ind_params).
Proof.
 rw /nested_binders_context /mvp_params map_rev List.rev_involutive map_map.
 clear. induction (ind_params md) as [|[na [b|] T s] Δ IH]; cbn; [reflexivity|discriminate|].
 intros h. now rw IH.
Qed.

Lemma tau_hole_p_of_mb_mt capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  tau_hole_p_arg Σt tg mt φ #|capsk| (map nb_type capsk) ui a p.
Proof.
 intros hh.
 destruct (tau_hole_p_typed_mt capsk ui a p hh) as (j & b & a0 & hb & -> & cu & hs & cuT & tfT & ha & hcu & hf & [ht]).
 move: ha hcu hf ht. rw /mvp_hole_pctx. set (Γ1 := nested_binders_context capsk). intros ha hcu hf ht.
 have hpa : forallb is_assumption md.(ind_params).
 { move: ha. rw /app_context forallb_app. by move/andP => [_ h]. }
 have emt : mt.(ind_params) = md.(ind_params).
 { rw tau_mt_params. exact (tau_params_context_mt hpa). }
 have hty : map decl_type Γ1 = List.rev (map nb_type capsk).
 { rw /Γ1 /nested_binders_context map_rev map_map. reflexivity. }
 exists j. eexists. exists a0, Γ1, (S #|md.(ind_params) ,,, Γ1|).
 refine (conj _ (conj (tau_mt_body j b hb) _)).
 { rw /mvp_hole_ref tau_target_npars_mt tau_mt_inst. reflexivity. }
 rw ?tau_mt_sort.
 refine (conj cu (conj (mvp_sort_free_closedu 0 _ hs) (conj hf (conj cuT (conj tfT (conj _ (conj _ (conj _ _)))))))).
 - rw /Γ1 /nested_binders_context List.length_rev length_map. reflexivity.
 - intros i d hd. rw -hty nth_error_map hd. reflexivity.
 - rw emt. apply Forall_forall. intros d hd.
   have hin : In d (md.(ind_params) ,,, Γ1) by (rw /app_context; apply in_or_app; apply in_app_or in hd; tauto).
   split.
   + have := proj1 (forallb_forall _ _) ha d hin. rw /is_assumption. by destruct (decl_body d).
   + exact (proj1 (forallb_forall _ _) hcu d hin).
 - rw emt. constructor.
   exact (PCUICWeakeningEnvTyp.weakening_env_typing_lookup
     (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σr, φ) _ _ _ ht Σt tau_lookup_agree_mt).
Qed.

(** Run 35: stated on the facts of [tau_open_typed_mt], which both open
    arms provide ([tau_open_typed_mt], [tau_open_i_typed_mt]). *)
Lemma tau_open_of_typed_mt capsk ui a p :
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥ ->
  tau_open_arg Σt tg mt φ #|capsk| (map nb_type capsk) ui a p.
Proof.
 intros (cu & cuT & tfT & ha & hcu & hf & [ht]).
 move: ha hcu hf ht. rw /mvp_hole_pctx. set (Γ1 := nested_binders_context capsk). intros ha hcu hf ht.
 have hpa : forallb is_assumption md.(ind_params).
 { move: ha. rw /app_context forallb_app. by move/andP => [_ h]. }
 have emt : mt.(ind_params) = md.(ind_params).
 { rw tau_mt_params. exact (tau_params_context_mt hpa). }
 have hty : map decl_type Γ1 = List.rev (map nb_type capsk).
 { rw /Γ1 /nested_binders_context map_rev map_map. reflexivity. }
 exists Γ1, #|md.(ind_params) ,,, Γ1|.
 refine (conj cu (conj hf (conj cuT (conj tfT (conj _ (conj _ (conj _ _))))))).
 - rw /Γ1 /nested_binders_context List.length_rev length_map. reflexivity.
 - intros i d hd. rw -hty nth_error_map hd. reflexivity.
 - rw emt. apply Forall_forall. intros d hd.
   have hin : In d (md.(ind_params) ,,, Γ1) by (rw /app_context; apply in_or_app; apply in_app_or in hd; tauto).
   split.
   + have := proj1 (forallb_forall _ _) ha d hin. rw /is_assumption. by destruct (decl_body d).
   + exact (proj1 (forallb_forall _ _) hcu d hin).
 - rw emt. constructor.
   exact (PCUICWeakeningEnvTyp.weakening_env_typing_lookup
     (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σr, φ) _ _ _ ht Σt tau_lookup_agree_mt).
Qed.

Lemma tau_open_of_mb_mt capsk ui a p : mvp_open_arg_mb rest md capsk ui a p = true ->
  tau_open_arg Σt tg mt φ #|capsk| (map nb_type capsk) ui a p.
Proof. intros hh. exact (tau_open_of_typed_mt capsk ui a p (tau_open_typed_mt capsk ui a p hh)). Qed.


(** Run 43: a lambda domain accepted by [mvp_dom_wb] is typed in the
    environment without the block, hence free of the target. *)
Lemma tau_free_of_dom_mt ue (hue : mvp_ue_ok ue (global_levels univs)) A s :
  mvp_dom_wb ue rest A s = true -> tau_free tg 0 A = true.
Proof.
 rw /mvp_dom_wb. destruct (mvp_dom_okb ue rest A s) eqn:h.
 - intros _. move: h. rw /mvp_dom_okb. move=> /andP [/andP [/andP [_ hfree] _] hck].
   exact (tau_free_of_check_mt ue hue _ _ hck hfree).
 - intros hi. destruct (mvp_dom_ib_inv _ _ _ _ hi) as (L & eL & hcu & hcl & hlv & hinf).
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh' := hue. rw eL in hh'. intros l hl. apply LevelSet.union_spec. right. exact (hh' l hl). }
   have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (NestedMvpCvLead.mvp_copy_cv rest).
   { exact (NestedMvpConv.mvp_cv_ext_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
   refine (tau_free_of_typing_mt A (tSort s) _).
   exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
       A [] _ hinf localenv_nil (NestedMvpInfer.mvp_levels_wb_wf (Σr, φ) L _ hL hlv)).
Qed.

(** G7c-3: the n-ary lambda key check gives the semantic telescope form. *)
Lemma tau_tele_ok_of_mt ue (hue : mvp_ue_ok ue (global_levels univs)) T s :
  mvp_tele_wb ue rest T s = true -> tau_tele_ok Σt φ ue T s.
Proof.
 rw /mvp_tele_wb. destruct (mvp_tele_okb ue rest T s) eqn:h; last first.
 { (* Run 43: the telescope accepted by the conversion-aware inference is
      typed in [Σr], hence in [Σt] *)
   intros hi. destruct (mvp_tele_ib_inv _ _ _ _ hi) as (L & eL & hcu & hcl & hcs & hlv & hinf).
   right. right. split; [exact hcu|split; [exact hcs|]]. constructor.
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh' := hue. rw eL in hh'. intros l hl. apply LevelSet.union_spec. right. exact (hh' l hl). }
   have hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) (NestedMvpCvLead.mvp_copy_cv rest).
   { exact (NestedMvpConv.mvp_cv_ext_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) rest). }
   have hT : (Σr, φ) ;;; [] |- T : tSort s.
   { exact (NestedMvpConv.mvp_infer_cv_sound (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)
       (pst := PCUICWeakeningEnvTyp.comparison_positivity_stable (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct)) (hup := hup)
       (lookup_global rest) mvp_poly_inst (Σr, φ) wfr (fun _ => eq_refl) (mvp_poly_inst_sound (Σr, φ)) _ hcvs
       T [] _ hinf localenv_nil (NestedMvpInfer.mvp_levels_wb_wf (Σr, φ) L _ hL hlv)). }
   exact (PCUICWeakeningEnvTyp.weakening_env_typing_lookup (gcc := PCUICStructuralGuardCorrect.structural_guard_checker_correct) (Σr, φ) _ _ _ hT Σt tau_lookup_agree_mt). }
 intros _. destruct T; try discriminate.
 - left. cbn [mvp_tele_okb] in h. apply eqb_eq in h. by eexists.
 - right. left. move: h. rw /mvp_tele_okb. move=> /andP [/andP [/andP [/andP [hcu hfree] _] hck] hcs].
   split; [exact hcu|split; [exact hcs|split; [exact hfree|]]].
   exact (mvp_check_mono _ _ _ tau_lookup_rest_mt _ _ _ hck).
Qed.

Lemma tau_lamn_of_spec_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk Δ a T :
  mvp_clamn_spec ue rest tg md capsk Δ a T -> tau_lamn Σt tg mt φ ue (#|Δ| + #|capsk|) a T.
Proof.
 induction 1 as [Δ j bd idx hb hidx hinst|Δ j bd idx L hb eL hidx hinst
                |Δ na na' sA sS A B t T' hrel hdom hr hsp heq hB hT' _ IH
                |Δ s1 s2 A hu h1 h2 _ IH].
 4:{ move: h1 h2 => /andP [h1 _] /andP [h2 _]. exact (tau_lamn_up Σt tg mt φ ue _ s1 s2 A hu h1 h2 IH). }
 - have hc := tau_mt_body j bd hb.
   have h := tau_lamn_leaf (orc := orc) (cf := cf) Σt tg mt φ ue (#|Δ| + #|capsk|) j _ idx hc.
   rw tau_target_npars_mt tau_mt_inst tau_mt_sort in h. exact h.
 - (* run 35: the leaf with widened index arguments; the value translation
      does not read the index arguments *)
   have hc := tau_mt_body j bd hb.
   have h := tau_lamn_leaf (orc := orc) (cf := cf) Σt tg mt φ ue (#|Δ| + #|capsk|) j _ idx hc.
   rw tau_target_npars_mt tau_mt_inst tau_mt_sort in h. exact h.
 - apply tau_lamn_lam; [exact (tau_free_of_dom_mt ue hue _ _ hdom)|exact hsp|exact (tau_tele_ok_of_mt ue hue _ _ hT')|exact IH].
Qed.

(** The key arguments accepted by the capture check have one of the four
    semantic forms. *)
Lemma tau_arg_r14_of_capb_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  p.(decl_body) = None -> mvp_arg_r14_capb_mt ue rest tg md mt capsk ui a p = true ->
  tau_arg_r14 Σt tg mt φ #|capsk| (map nb_type capsk) ue ui a p.
Proof.
 intros hpb h. unfold tau_arg_r14.
   unfold mvp_arg_r14_capb_mt in h.
   destruct (mvp_lamccopyref_arg_mb_mt ue rest tg md mt capsk ui a p) eqn:elc.
   { (* run 11 (C4): a lambda over a reference to an indexed copy at
        capture variables is a lambda argument read in the compiled target *)
     right; right; left.
     destruct (mvp_lamccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ elc) as (na & na' & sA & b & j & bd & A & rs & -> & ep & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & _).
     subst b.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (ex_intro _ rs (conj _ (conj hb (conj ep _)))))))))).
     - rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity.
     - exact (tau_free_of_check_mt ue hue _ _ hck hfree). }
   rw orb_false_r in h. unfold mvp_arg_r10_capb_mt in h.
   destruct (mvp_ccopyref_arg_mb_mt tg md mt capsk ui a p) eqn:ecc.
   { (* run 10 stage 3: a reference to an indexed copy at capture variables
        is an indexed direct argument read in the compiled target *)
     right; right; right; right; left.
     destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ ecc) as (j & b & rs & -> & _ & hb & ht & _ & _).
     exists j, b, rs. split; [|split; [exact hb|exact ht]].
     rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity. }
   rw orb_false_r in h. unfold mvp_arg_s5_capb_mt in h.
   destruct (mvp_lamcopyref_arg_mb_mt _ _ _ _ _ _ _ a p) eqn:elr.
   { (* run 9 stage 3: a lambda over a reference to an earlier copy is a
        lambda argument read in the compiled target *)
     right; right; left.
     destruct (mvp_lamcopyref_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ elr) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hj & hb & eb & hbi).
     subst b.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (ex_intro _ [] (conj _ (conj hb (conj ep _)))))))))).
     - rw tau_target_npars_mt app_nil_r; rw ?tau_mt_inst ?tau_mt_sort; reflexivity.
     - exact (tau_free_of_check_mt ue hue _ _ hck hfree). }
   rw orb_false_r in h.
   destruct (mvp_copyref_arg_mb_mt tg md mt #|capsk| ui a p) eqn:ecr.
   { (* run 9 stage 2: a reference to an earlier copy is a direct argument
        read in the compiled target *)
     left. destruct (mvp_copyref_arg_mb_mt_inv _ _ _ _ _ _ _ ecr) as (j & b & -> & _ & hb & ht & _).
     eexists j, b. split; [|split; [exact hb|exact ht]].
     rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity. }
   rw orb_false_r in h. unfold mvp_arg_r9_capb in h.
   destruct (mvp_par_arg_okb ue rest md capsk ui a p) eqn:e00.
   { (* gate gap (d2): a parameter variable of the block *)
     right; right; right; right; right; right.
     destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ e00) as (i & d & T' & -> & hn & et & hcT & hfree & hck).
     exists i, (nested_binder_decl (mvp_param_binder d)).
     split; [reflexivity|split; [|split; [reflexivity|split; [exact et|]]]].
     - rw tau_mt_params.
       rw /nested_binders_context /mvp_params map_rev List.rev_involutive map_map nth_error_map hn. reflexivity.
     - cbn [decl_type nested_binder_decl mvp_param_binder vass nb_type]. rw et.
       exact (tau_free_of_check_mt ue hue _ _ hck hfree). }
   rw orb_false_r in h.
   destruct (mvp_up_arg_okb ue rest ui a p) eqn:e0.
   { (* E2 stage 1b: a closed key argument with lifts *)
     right; left.
     destruct (mvp_up_arg_okb_inv _ _ _ _ _ e0) as (L & eL & hcu & hlv & hca & hcT & hck).
     split.
     - right. rw /mvp_up_arg_okb eL hcu hlv hca hcT /=. exact (NestedMvpInfer.mvp_check_up_mono _ _ _ tau_lookup_rest_mt _ _ _ hck).
     - have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
       { have hh := hue. rw eL in hh. intros l hl. apply LevelSet.union_spec. right. exact (hh l hl). }
       exact (tau_free_of_typing_mt _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil)). }
   rw orb_false_r in h.
   destruct (mvp_direct_arg_mb tg md #|capsk| ui a p) eqn:e1.
   { left. destruct (mvp_direct_arg_mb_inv _ _ _ _ _ _ e1) as (j & b & -> & hb & ht & _).
     eexists j, _. split; [|split; [exact (tau_mt_body j b hb)|rw tau_mt_sort; exact ht]].
     rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity. }
   destruct (mvp_closed_arg_okb ue rest ui a p) eqn:e2.
   { right; left. split.
     - left. move: e2. rw /mvp_closed_arg_okb. move=> /andP [h1 h2]. rw h1 /=. exact (mvp_check_mono _ _ _ tau_lookup_rest_mt _ _ _ h2).
     - move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck].
       exact (tau_free_of_check_mt ue hue _ _ hck hfree). }
   destruct (mvp_lam_arg_mb ue rest tg md #|capsk| ui a p) eqn:e3.
   { right; right; left.
     destruct (mvp_lam_arg_mb_inv _ _ _ _ _ _ _ _ e3) as (na & na' & sA & b & j & bd & A & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & hbi).
     subst b. have hc := tau_mt_body j bd hb.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (ex_intro _ [] (conj _ (conj hc (conj _ _)))))))))).
     - rw tau_target_npars_mt app_nil_r; rw ?tau_mt_inst ?tau_mt_sort; reflexivity.
     - rw tau_mt_sort; exact ep.
     - exact (tau_free_of_check_mt ue hue _ _ hck hfree). }
   cbn [orb] in h.
   destruct (mvp_clam_arg_mb ue rest tg md capsk ui a p) eqn:e4.
   { (* G7c-1: a lambda key argument whose body is the block at index
        arguments over the captures and the binder *)
     right; right; left.
     destruct (mvp_clam_arg_mb_inv _ _ _ _ _ _ _ _ e4) as (na & na' & sA & b & j & bd & A & idx & -> & ep & hrel & hcu & hfree & hca & hck & hr & hb & eb & _).
     subst b. have hc := tau_mt_body j bd hb.
     refine (ex_intro _ na (ex_intro _ na' (ex_intro _ sA (ex_intro _ j (ex_intro _ _ (ex_intro _ A (ex_intro _ idx (conj _ (conj hc (conj _ _)))))))))).
     - rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity.
     - rw tau_mt_sort; exact ep.
     - exact (tau_free_of_check_mt ue hue _ _ hck hfree). }
   destruct (mvp_clamn_arg_mb ue rest tg md capsk ui a p) eqn:e5.
   { (* G7c-3: a lambda telescope whose body is the block *)
     right; right; right; right; right; left.
     exact (tau_lamn_of_spec_mt ue hue capsk [] a _ (mvp_clamn_mbP _ _ _ _ _ _ _ _ e5)). }
   rw !orb_false_r in h. destruct (orb_prop _ _ h) as [h'|hcd]; [destruct (orb_prop _ _ h') as [hc|hid]; clear h'|].
   3:{ (* G7b-2: a direct argument at index arguments over the captures *)
     right; right; right; right; left.
     destruct (mvp_cdirect_arg_mb_inv _ _ _ _ _ _ _ _ hcd) as (j & b & idx & -> & hb & ht & _).
     eexists j, _, idx. split; [|split; [exact (tau_mt_body j b hb)|rw tau_mt_sort; exact ht]].
     rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity. }
   { right; right; right; left.
     destruct (mvp_cap_arg_okb_inv _ _ _ _ hc) as (j & nb & -> & hj & hty & _).
     destruct (nth_error_rev_some _ _ _ hj) as [hlt hj'].
     exists j, (nb_type nb). split; [reflexivity|split; [exact hlt|split; [|exact (eq_sym hty)]]].
     rw nth_error_map hj'. reflexivity. }
   (* G7b-1: a direct argument at closed index arguments *)
   right; right; right; right; left.
   destruct (mvp_idirect_arg_mb_inv _ _ _ _ _ _ _ _ hid) as (j & b & idx & -> & hb & ht & _).
   eexists j, _, idx. split; [|split; [exact (tau_mt_body j b hb)|rw tau_mt_sort; exact ht]].
   rw tau_target_npars_mt; rw ?tau_mt_inst ?tau_mt_sort; reflexivity.
Qed.

(** Run 39 (D1): a lift chain read by [mvp_upc] is a chain of
    [tau_lamn_up] steps: every lift is accepted by the oracle between sorts
    free of universe variables ([mvp_ue_sortb]). *)
Lemma tau_lamn_upc_mt ue q t sT s0 x : mvp_upc ue t sT = Some (s0, x) ->
  tau_lamn Σt tg mt φ ue q x (tSort s0) -> tau_lamn Σt tg mt φ ue q t (tSort sT).
Proof.
 induction t in sT |- *; cbn [mvp_upc]; try (intros [= <- <-]; exact id).
 case: ifP => // e. apply eqb_eq in e. subst sT. case: ifP => // hu. case: ifP => // hs1. case: ifP => // hs2 h hx.
 move: hs1 hs2 => /andP [h1 _] /andP [h2 _].
 apply tau_lamn_up; [exact hu|exact h1|exact h2|exact (IHt _ h hx)].
Qed.

(** Run 39 (D1): a lifted reference to a copy is the telescope form with no
    binder: the stripped reference is a leaf read in the compiled target. *)
Lemma tau_lamn_of_upcopy_mt ue capsk ui a p : mvp_upcopy_arg_mb_mt ue tg md mt capsk ui a p = true ->
  tau_lamn Σt tg mt φ ue #|capsk| a (subst_instance ui p.(decl_type)).
Proof.
 intros h. destruct (mvp_upcopy_arg_mb_mt_inv _ _ _ _ _ _ _ _ h) as (s' & s0 & x & _ & hT & hu & hc0 & hcc).
 rw hT. apply (tau_lamn_upc_mt ue _ a s' s0 x hu).
 destruct (mvp_ccopyref_arg_mb_mt_inv _ _ _ _ _ _ _ hcc) as (j & b & rs & ex & _ & hb & ht & _ & _).
 cbn [decl_type] in ht. rw (PCUICUnivSubst.closedu_subst_instance ui _ hc0) in ht.
 have h' := tau_lamn_leaf (orc := orc) (cf := cf) Σt tg mt φ ue #|capsk| j _ rs hb.
 rw tau_target_npars_mt tau_mt_inst in h'. rw ex ht. exact h'.
Qed.

(** Run 48 (route G), run 51 (route E): a lambda over a lifted reference
    to an indexed copy, at a domain accepted by [mvp_dom_wb]
    ([mvp_lamupx_arg_mb] of NestedMvpTarget.v), is the telescope form with
    one binder: a [tau_lamn_lam] step over the lift chain
    ([tau_lamn_upc_mt]) over a leaf read in the compiled target.  No new
    semantic class: the domain is free of the target ([tau_free_of_dom_mt]),
    lifts included. *)
Lemma tau_lamn_of_lamupx_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  mvp_lamupx_arg_mb_mt ue rest tg md mt capsk ui a p = true ->
  tau_lamn Σt tg mt φ ue #|capsk| a (subst_instance ui p.(decl_type)).
Proof.
 intros h.
 destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & -> & ep & _ & hu & hrel & hdom & hr & hj & hb & eb & _).
 rw ep. apply tau_lamn_lam.
 - exact (tau_free_of_dom_mt ue hue A sA hdom).
 - by destruct b.
 - left. by eexists.
 - apply (tau_lamn_upc_mt ue _ body b c _ hu). subst c.
   have h' := tau_lamn_leaf (orc := orc) (cf := cf) Σt tg mt φ ue (S #|capsk|) j _ rs hb.
   rw tau_target_npars_mt tau_mt_inst in h'. exact h'.
Qed.

(** The run 48 class ([mvp_lamupc_arg_mb] of NestedMvpTarget.v), which the
    run 51 class contains.  Read by [tau_arg_of_capb_mt] since run 49 (last
    arm of [mvp_arg_capb], behind [mvp_gx]). *)
Lemma tau_lamn_of_lamupc_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  mvp_lamupc_arg_mb_mt ue rest tg md mt capsk ui a p = true ->
  tau_lamn Σt tg mt φ ue #|capsk| a (subst_instance ui p.(decl_type)).
Proof.
 intros h. exact (tau_lamn_of_lamupx_mt ue hue capsk ui a p (mvp_lamupx_of_lamupc _ _ _ _ _ _ _ _ _ h)).
Qed.

Lemma tau_arg_of_capb_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  p.(decl_body) = None -> mvp_arg_capb_mt ue rest tg md mt capsk ui a p = true ->
  tau_arg_g Σt tg mt φ #|capsk| (map nb_type capsk) ue ui a p.
Proof.
 intros hpb h. split; [exact hpb|]. move: h. rw mvp_arg_capb_mt_orb.
 destruct (mvp_arg_r14_capb_mt ue rest tg md mt capsk ui a p) eqn:h14 => /= h.
 - left. exact (tau_arg_r14_of_capb_mt ue hue capsk ui a p hpb h14).
 - move/orP: h => [h|/andP [_ h]].
   2:{ (* Run 55: the run 51 class, behind [mvp_ax] *)
       left. right; right; right; right; right; left.
       exact (tau_lamn_of_lamupx_mt ue hue capsk ui a p h). }
   move/orP: h => [h|/andP [_ h]].
   2:{ (* Run 49 (route G): a lambda over a lifted reference to an
          indexed copy is the telescope form *)
       left. right; right; right; right; right; left.
       exact (tau_lamn_of_lamupc_mt ue hue capsk ui a p h). }
   move/orP: h => [h|h].
   2:{ (* Run 43: the telescope check with telescopes at the
          conversion-aware inference is the telescope form *)
       move/andP: h => [_ h].
       destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ h) as [h'|[_ h']].
       - left. right; right; right; right; right; left.
         refine (tau_lamn_of_spec_mt ue hue capsk [] a _ _). eapply mvp_clamn_arg_ibP. exact h'.
       - (* Run 45 (D2, step (d)): the open arm at the extended oracle
            feeds the run 21 open class *)
         right. right. right.
         exact (tau_open_of_typed_mt capsk ui a p (tau_open_d_typed_mt ue hue _ mvp_px_ok capsk ui a p h')). }
   move/orP: h => [h|h].
   2:{ (* Run 35 (N3): the open arm at the lift-aware inference feeds the
          run 21 open class *)
       move/andP: h => [_ h]. right. right. right.
       exact (tau_open_of_typed_mt capsk ui a p (tau_open_i_typed_mt ue hue _ mvp_px_ok capsk ui a p h)). }
   move/orP: h => [h|h].
   2:{ (* Run 39 (D1): a lifted reference to a copy *)
       move/andP: h => [_ h]. left. right; right; right; right; right; left.
       exact (tau_lamn_of_upcopy_mt ue capsk ui a p h). }
   move/orP: h => [h|h].
   2:{ (* Run 30 (S2): a lifted direct occurrence is the telescope form
          with no binder *)
       left. right; right; right; right; right; left.
       refine (tau_lamn_of_spec_mt ue hue capsk [] a _ _). eapply mvp_s2_arg_mb_spec. exact h. }
   right. move: h. rw mvp_hole_x_mb_orb. move/orP => [h|h].
   + left. exact (tau_hole_of_mb_mt #|capsk| ui a p h).
   + right. move/andP: h => [_ /orP [h|/andP [_ h]]].
     * left. exact (tau_hole_p_of_mb_mt capsk ui a p h).
     * right. exact (tau_open_of_mb_mt capsk ui a p h).
Qed.

(** Run 39 (D1): a target-free term is not a lifted target reference. *)
Lemma tau_free_strip_copy_mt k a J u args : tau_free tg k a = true -> mvp_strip_up a = tInd (mkInd tg J) u args -> False.
Proof.
 induction a in k |- *; cbn [mvp_strip_up]; try discriminate.
 all: intros hf hs; first
   [ inversion hs; subst; move: hf; rw /tau_free /=; rw eqb_refl; discriminate
   | match goal with IH : forall k, tau_free tg k _ = true -> _ |- _ => exact (IH k hf hs) end ].
Qed.

(** A target-free hole filled at [k] can only produce a lifted target
    reference by being the hole itself. *)
Lemma tau_subst_strip_hole_mt K k H a0 J u args : tau_free tg K a0 = true ->
  mvp_strip_up (subst [H] k a0) = tInd (mkInd tg J) u args -> mvp_strip_up (lift0 k H) = tInd (mkInd tg J) u args.
Proof.
 induction a0 in K |- *; cbn [subst mvp_strip_up]; try discriminate.
 all: intros hf hsx.
 all: first
  [ match goal with IH : forall K, tau_free tg K _ = true -> _ |- _ => exact (IH K hf hsx) end
  | injection hsx; intros _ _ e1; exfalso; refine (tau_free_strip_copy_mt K _ J _ _ hf _); cbn [mvp_strip_up]; rw e1; reflexivity
  | match type of hsx with context [Nat.leb ?x ?y] => destruct (Nat.leb_spec x y) end;
    [ match type of hsx with context [?x - ?y] => destruct (x - y) as [|[|]] end; cbn in hsx;
      [exact hsx|discriminate hsx|discriminate hsx]
    | cbn in hsx; discriminate hsx ] ].
Qed.

Lemma tau_hole_x_not_upcopy_mt capsk ui a p J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> mvp_strip_up a = tInd (mkInd tg J) u args -> False.
Proof.
 intros h hJ hs. move: h. rw mvp_hole_x_mb_orb. move/orP => [h|h].
 - destruct (tau_hole_inv_mt _ ui _ p h) as (j & b & a0 & hb & ea & hf). rw ea in hs.
   have e := tau_subst_strip_hole_mt _ 0 _ a0 _ _ _ hf hs. rw lift0_id /mvp_hole_ref in e. cbn [mvp_strip_up] in e.
   injection e; intros; subst. apply nth_error_Some_length in hb. lia.
 - move/andP: h => [_ /orP [h|/andP [_ h]]].
   + destruct (tau_hole_p_inv_mt capsk ui _ p h) as (j & b & a0 & K & hb & ea & hf). rw ea in hs.
     have e := tau_subst_strip_hole_mt _ 0 _ a0 _ _ _ hf hs. rw lift0_id /mvp_hole_ref in e. cbn [mvp_strip_up] in e.
     injection e; intros; subst. apply nth_error_Some_length in hb. lia.
   + destruct (tau_open_typed_mt capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _). exact (tau_free_strip_copy_mt _ _ _ _ _ hf hs).
Qed.

(** Run 39 (D1): a lifted reference to a copy is accepted by the capture
    gate only through the lifted copy reference class. *)
Lemma tau_capb_upcopy_only_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p J u args :
  mvp_noup a = false -> mvp_strip_up a = tInd (mkInd tg J) u args -> #|md.(ind_bodies)| <= J ->
  mvp_arg_capb_mt ue rest tg md mt capsk ui a p = true -> mvp_upcopy_arg_mb_mt ue tg md mt capsk ui a p = true.
Proof.
 intros hnu hs hJ. rw mvp_arg_capb_mt_orb.
 move/orP => [h|/andP [_ h]].
 2:{ (* run 55: the run 51 lambda class is not a lift *)
     exfalso.
     destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ h) as (na & na' & sA & b & c & j & bd & A & rs & body & ea & _).
     rw ea in hnu. discriminate hnu. }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ (* run 49: the lambda class is not a lift *)
     exfalso.
     destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ (mvp_lamupx_of_lamupc _ _ _ _ _ _ _ _ _ h)) as (na & na' & sA & b & c & j & bd & A & rs & body & ea & _).
     rw ea in hnu. discriminate hnu. }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ exfalso. destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ h) as [h'|[_ h']].
     - eapply mvp_clamn_spec_strip_copy; [eapply mvp_clamn_arg_ibP; exact h'|exact hs|exact hJ].
     - destruct (tau_open_d_typed_mt ue hue _ mvp_px_ok capsk ui _ p h') as (_ & _ & _ & _ & _ & hf & _).
       exact (tau_free_strip_copy_mt _ _ _ _ _ hf hs). }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ exfalso. destruct (tau_open_i_typed_mt ue hue _ mvp_px_ok capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _).
     exact (tau_free_strip_copy_mt _ _ _ _ _ hf hs). }
 move/orP: h => [h|/andP [_ h]]; [|exact h].
 exfalso. move/orP: h => [h|h].
 2:{ eapply mvp_clamn_spec_strip_copy; [eapply mvp_s2_arg_mb_spec; exact h|exact hs|exact hJ]. }
 move/orP: h => [h|h]; [|exact (tau_hole_x_not_upcopy_mt _ _ _ _ _ _ _ h hJ hs)].
 move: h. rw /mvp_arg_r14_capb_mt /mvp_arg_r10_capb_mt /mvp_arg_s5_capb_mt /mvp_arg_r9_capb.
 destruct (mvp_closed_arg_okb ue rest ui a p) eqn:e2.
 { move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck] _.
   exact (tau_free_strip_copy_mt _ _ _ _ _ (tau_free_of_check_mt ue hue _ _ hck hfree) hs). }
 destruct (mvp_up_arg_okb ue rest ui a p) eqn:e0.
 { destruct (mvp_up_arg_okb_inv _ _ _ _ _ e0) as (L & eL & hcu & hlv & hca & hcT & hck). intros _.
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh := hue. rw eL in hh. intros l hl. apply LevelSet.union_spec. right. exact (hh l hl). }
   exact (tau_free_strip_copy_mt _ _ _ _ _ (tau_free_of_typing_mt _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil)) hs). }
 destruct (mvp_clamn_arg_mb ue rest tg md capsk ui a p) eqn:e4.
 { intros _. rw /mvp_clamn_arg_mb in e4. eapply mvp_clamn_spec_strip_copy; [eapply mvp_clamn_mbP; exact e4|exact hs|exact hJ]. }
 destruct (mvp_par_arg_okb ue rest md capsk ui a p) eqn:e5.
 { intros _. destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ e5) as (i & d & T' & ea & _). rw ea in hnu. discriminate hnu. }
 destruct a; try discriminate hnu. cbn. discriminate.
Qed.

(** Run 49 (route G): the same for a lambda over a lifted reference to a
    copy: the capture gate accepts it only through [mvp_lamupc_arg_mb],
    stated in the run 51 class [mvp_lamupx_arg_mb] that contains it (so
    that the consumer, [tau_inner_copy_ref], is already proved for the
    lifted domains of route E). *)
Lemma tau_free_lam_strip_copy_mt k na sA sS A B b J u args :
  tau_free tg k (tLambda na sA sS A B b) = true -> mvp_strip_up b = tInd (mkInd tg J) u args -> False.
Proof.
 intros hf. apply (tau_free_strip_copy_mt (S k) b J u args).
 move: hf. rw /tau_free. cbn [wfm]. move=> /andP [_ hf]. exact hf.
Qed.

Lemma tau_hole_subst_not_lamup_mt K m j a0 na sA sS A B b J u args :
  j < #|md.(ind_bodies)| -> #|md.(ind_bodies)| <= J -> tau_free tg K a0 = true ->
  tLambda na sA sS A B b = subst [mvp_hole_ref tg md m j] 0 a0 -> mvp_strip_up b = tInd (mkInd tg J) u args -> False.
Proof.
 intros hj hJ hf ea hs. rw /mvp_hole_ref in ea. destruct a0; try discriminate ea.
 - destruct n as [|[|n]]; cbn in ea; discriminate ea.
 - cbn [subst] in ea. injection ea; intros; subst.
   move: hf. rw /tau_free. cbn [wfm]. move=> /andP [_ hf].
   have e := tau_subst_strip_hole_mt _ 1 _ _ _ _ _ hf hs. cbn [lift mvp_strip_up] in e.
   injection e; intros; subst. lia.
Qed.

Lemma tau_capb_lamup_only_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui p na sA sS A B b J u args :
  mvp_noup b = false -> mvp_strip_up b = tInd (mkInd tg J) u args -> #|md.(ind_bodies)| <= J ->
  mvp_arg_capb_mt ue rest tg md mt capsk ui (tLambda na sA sS A B b) p = true ->
  mvp_lamupx_arg_mb_mt ue rest tg md mt capsk ui (tLambda na sA sS A B b) p = true.
Proof.
 intros hnu hs hJ. rw mvp_arg_capb_mt_orb.
 move/orP => [h|/andP [_ h]]; [|exact h].
 move: h.
 move/orP => [h|/andP [_ h]]; [|exact (mvp_lamupx_of_lamupc _ _ _ _ _ _ _ _ _ h)].
 exfalso. move: h.
 move/orP => [h|/andP [_ h]].
 2:{ destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ h) as [h'|[_ h']].
     - eapply mvp_clamn_arg_ibP in h'. inversion h'; subst.
       eapply mvp_clamn_spec_strip_copy; [eassumption|exact hs|exact hJ].
     - destruct (tau_open_d_typed_mt ue hue _ mvp_px_ok capsk ui _ p h') as (_ & _ & _ & _ & _ & hf & _).
       exact (tau_free_lam_strip_copy_mt _ _ _ _ _ _ _ _ _ _ hf hs). }
 move: h.
 move/orP => [h|/andP [_ h]].
 2:{ destruct (tau_open_i_typed_mt ue hue _ mvp_px_ok capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _).
     exact (tau_free_lam_strip_copy_mt _ _ _ _ _ _ _ _ _ _ hf hs). }
 move/orP: h => [h|/andP [_ h]].
 2:{ have hn := proj1 (proj2_sig (projT2 (projT2 (mvp_upcopy_arg_mb_mt_inv _ _ _ _ _ _ _ _ h)))). discriminate hn. }
 move/orP: h => [h|h].
 2:{ have hn := mvp_s2_arg_mb_noup _ _ _ _ _ _ _ _ h. discriminate hn. }
 move/orP: h => [h|h].
 2:{ move: h. rw mvp_hole_x_mb_orb. move/orP => [h|h].
     - destruct (tau_hole_inv_mt _ ui _ p h) as (j & b0 & a0 & hb & ea & hf).
       exact (tau_hole_subst_not_lamup_mt _ _ _ _ _ _ _ _ _ _ _ _ _ (nth_error_Some_length hb) hJ hf ea hs).
     - move/andP: h => [_ /orP [h|/andP [_ h]]].
       + destruct (tau_hole_p_inv_mt capsk ui _ p h) as (j & b0 & a0 & K & hb & ea & hf).
         exact (tau_hole_subst_not_lamup_mt _ _ _ _ _ _ _ _ _ _ _ _ _ (nth_error_Some_length hb) hJ hf ea hs).
       + destruct (tau_open_typed_mt capsk ui _ p h) as (_ & _ & _ & _ & _ & hf & _).
         exact (tau_free_lam_strip_copy_mt _ _ _ _ _ _ _ _ _ _ hf hs). }
 move: h. rw /mvp_arg_r14_capb_mt /mvp_arg_r10_capb_mt /mvp_arg_s5_capb_mt /mvp_arg_r9_capb.
 destruct (mvp_closed_arg_okb ue rest ui _ p) eqn:e2.
 { move: e2. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [_ hfree] _] _] hck] _.
   exact (tau_free_lam_strip_copy_mt _ _ _ _ _ _ _ _ _ _ (tau_free_of_check_mt ue hue _ _ hck hfree) hs). }
 destruct (mvp_up_arg_okb ue rest ui _ p) eqn:e0.
 { destruct (mvp_up_arg_okb_inv _ _ _ _ _ e0) as (L & eL & hcu & hlv & hca & hcT & hck). intros _.
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh := hue. rw eL in hh. intros l hl. apply LevelSet.union_spec. right. exact (hh l hl). }
   exact (tau_free_lam_strip_copy_mt _ _ _ _ _ _ _ _ _ _ (tau_free_of_typing_mt _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] _ _ hL hck hlv localenv_nil)) hs). }
 destruct (mvp_clamn_arg_mb ue rest tg md capsk ui _ p) eqn:e4.
 { intros _. rw /mvp_clamn_arg_mb in e4. apply mvp_clamn_mbP in e4. inversion e4; subst.
   eapply mvp_clamn_spec_strip_copy; [eassumption|exact hs|exact hJ]. }
 destruct (mvp_par_arg_okb ue rest md capsk ui _ p) eqn:e5.
 { intros _. destruct (mvp_par_arg_okb_inv _ _ _ _ _ _ _ e5) as (i & d & T' & ea & _). discriminate ea. }
 destruct b; try discriminate hnu. cbn. destruct B; cbn; discriminate.
Qed.

(** The key arguments accepted by the run-11 capture check (kept under its
    own name) have one of the semantic forms. *)
Lemma tau_args_of_capb_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk k cmd : forallb is_assumption cmd.(ind_params) ->
  mvp_args_r11_capb_mt ue rest tg md mt capsk k cmd = true ->
  Forall2 (tau_arg_g Σt tg mt φ #|capsk| (map nb_type capsk) ue k.1.2) k.2 (List.rev cmd.(ind_params)).
Proof.
 intros hpa hargs. unfold mvp_args_r11_capb_mt in hargs. apply andb_prop in hargs as [hargs htel].
 apply All_Forall.forallb2_Forall2 in hargs.
 have hpa' : forall d, In d (List.rev cmd.(ind_params)) -> d.(decl_body) = None.
 { intros d hd. apply In_rev in hd. have := proj1 (forallb_forall _ _) hpa d hd. rw /is_assumption. by destruct (decl_body d). }
 induction hargs as [|a p args ps h _ IH]; constructor.
 - exact (tau_arg_of_capb_mt ue hue capsk k.1.2 a p (hpa' p (or_introl eq_refl)) h).
 - apply IH. intros d hd. exact (hpa' d (or_intror hd)).
Qed.

(** Run 144: the safety test of the dependent check, factored out. *)
Lemma tau_dsafe_of_argb ue (hue : mvp_ue_ok ue (global_levels univs)) ui a p :
  mvp_dsafe_argb ue rest ui a p = true -> tau_dsafe tg a.
Proof.
 rw /mvp_dsafe_argb => /orP [hc|hc].
 - move: hc. rw /mvp_closed_arg_okb. move=> /andP [/andP [/andP [/andP [hcu hfree] _] _] hck].
   split; [exact hcu|exact (tau_free_of_check_mt ue hue _ _ hck hfree)].
 - destruct (mvp_up_arg_okb_inv _ _ _ _ _ hc) as (L & eL & hcu & hlv & hca & hcT & hck).
   split; [exact hcu|].
   have hL : LevelSet.Subset L (global_ext_levels (Σr, φ)).
   { have hh := hue. rw eL in hh. intros l hl0. apply LevelSet.union_spec. right. exact (hh l hl0). }
   exact (tau_free_of_typing_mt _ _ (NestedMvpInfer.mvp_check_up_sound (Σr, φ) (hup := hup) L [] a _ hL hck hlv localenv_nil)).
Qed.

(** Run 12 (D): the dependent key-argument check. *)
Lemma tau_dargs_of_go_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui : forall args ps prev safe,
  (forall j, j < #|prev| -> nth j safe false = true -> tau_dsafe tg (nth j prev (tRel 0))) -> #|safe| = #|prev| ->
  mvp_dargs_go_mt ue rest tg md mt capsk ui prev safe args ps = true ->
  tau_dargs Σt tg mt φ #|capsk| (map nb_type capsk) ue ui prev args ps.
Proof.
 induction args as [|a args IH]; intros [|p ps] prev safe hsafe hl h; cbn in h; try discriminate; [constructor|].
 move/andP: h => [/andP [/andP [/andP [hass hT] hdeps] ha] hrest].
 have hpb : p.(decl_body) = None by move: hass; rw /is_assumption; destruct (decl_body p).
 constructor.
 - exact hpb.
 - exact (tau_arg_of_capb_mt ue hue capsk ui a (mvp_inst_decl ui prev p) eq_refl ha).
 - intros j hj hocc. apply hsafe; [exact hj|].
   move: hdeps. rw /mvp_ddeps_okb => /forallb_forall hd.
   have := hd j. rw in_seq hl. move=> /(_ (conj (Nat.le_0_l _) hj)). rw hocc orb_false_r. exact.
 - refine (IH ps (a :: prev) _ _ _ hrest); [|cbn; congruence].
   intros [|j] hj; cbn.
   + exact (tau_dsafe_of_argb ue hue ui a _).
   + intros hs. apply hsafe; [cbn in hj; lia|exact hs].
Qed.

Lemma tau_key_args_of_capb_mt ue (hue : mvp_ue_ok ue (global_levels univs)) capsk k cmd : forallb is_assumption cmd.(ind_params) ->
  mvp_args_capb_mt ue rest tg md mt capsk k cmd = true ->
  tau_key_args Σt tg mt φ #|capsk| (map nb_type capsk) ue k.1.2 k.2 (List.rev cmd.(ind_params)).
Proof.
 intros hpa. rw /mvp_args_capb_mt => /orP [h|h]; [left; exact (tau_args_of_capb_mt ue hue capsk k cmd hpa h)|right].
 move/andP: h => [h _]. refine (tau_dargs_of_go_mt ue hue capsk _ _ _ [] [] _ eq_refl h).
 intros j hj. cbn in hj. lia.
Qed.

End TArgsMt.

End TContainerMt.

Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let g' := tau_target_genv_at gt tg mt caps.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (tgof : genv_target_of tg g0 gt) (modeled : realized_env_model Σt gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (copy : mvp_copy_capb rest kn tg md = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md cmd) (global_levels univs))
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ)))
  (blk : tau_block_okb tg mt = true).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.


(** Thin instances at [mt := mvp_compile rest kn tg md] (run 142). *)
Lemma tau_lookup_rest c d : lookup_global rest c = Some d -> lookup_global (declarations Σt) c = Some d.
Proof. intros; eapply tau_lookup_rest_mt; eassumption. Qed.

Lemma tau_free_of_check ue (hue : mvp_ue_ok ue (global_levels univs)) x T :
  mvp_check (lookup_global rest) mvp_mono_inst [] x T -> mvp_ufreeb ue x -> tau_free tg 0 x = true.
Proof. intros; eapply tau_free_of_check_mt; eassumption. Qed.

Lemma tau_free_of_typing x T : (Σr, φ) ;;; [] |- x : T -> tau_free tg 0 x = true.
Proof. intros; eapply tau_free_of_typing_mt; eassumption. Qed.

Lemma tau_xtype_free ue (hue : mvp_ue_ok ue (global_levels univs)) A :
  mvp_xtypeb ue rest A = true -> tau_free tg 0 A = true.
Proof. intros; eapply tau_xtype_free_mt; eassumption. Qed.

Lemma tau_xok_mem ue (hue : mvp_ue_ok ue (global_levels univs)) ut γ x A :
  mvp_xokb ue rest x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof. intros; eapply tau_xok_mem_mt; eassumption. Qed.

Lemma tau_caps_free ue (hue : mvp_ue_ok ue (global_levels univs)) capsk : mvp_cap_tel_wb ue rest mvp_wx capsk = true ->
  forallb (tau_free tg 0) (map nb_type capsk) = true.
Proof. intros; eapply tau_caps_free_mt; eassumption. Qed.

Lemma tau_lookup_agree : PCUICWeakeningEnv.lookup_agree Σr Σt.
Proof. intros; eapply tau_lookup_agree_mt; eassumption. Qed.

Lemma tau_reinterp ut Γ x T γ : (Σr, φ) ;;; Γ |- x : T -> closedu 0 x = true ->
  interp g' (subst_instance_valuation ut v) γ x ≡ interp gt v γ x.
Proof. intros; eapply tau_reinterp_mt; eassumption. Qed.

Lemma tau_reinterp0 ut B T γ1 γ2 : (Σr, φ) ;;; [] |- B : T -> closedu 0 B = true ->
  interp g' (subst_instance_valuation ut v) γ1 B ≡ interp gt v γ2 B.
Proof. intros; eapply tau_reinterp0_mt; eassumption. Qed.

Lemma tau_sat_ctx_of Γ0 : forall γ0, (forall d, In d Γ0 -> d.(decl_body) = None) ->
  (forall i d, nth_error Γ0 i = Some d -> γ0 i ∈ interp gt v (fun k => γ0 (S i + k)) d.(decl_type)) ->
  sat_ctx gt v γ0 Γ0.
Proof. intros; eapply tau_sat_ctx_of_mt; eassumption. Qed.

Lemma mvp_xo_rels_nth n k : forall i, i < k -> nth i (mvp_xo_rels n k) (tRel 0) = tRel (n + i).
Proof. intros; eapply mvp_xo_rels_nth_mt; eassumption. Qed.

Lemma tau_xoko_mem ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms γ x A :
  (forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_xoko rest ue doms x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof. intros; eapply tau_xoko_mem_mt; eassumption. Qed.

Lemma tau_xokw_mem ue (hue : mvp_ue_ok ue (global_levels univs)) ut doms X γ x A :
  (mvp_is_app X = true -> forall i B, nth_error doms i = Some B -> mvp_wfu 0 B = true ->
     γ i ∈ interp g' (subst_instance_valuation ut v) junk B) ->
  mvp_beta_xokw ue rest doms X x A = true ->
  interp g' (subst_instance_valuation ut v) γ x ∈ interp g' (subst_instance_valuation ut v) γ A.
Proof. intros; eapply tau_xokw_mem_mt; eassumption. Qed.

Lemma tau_nok_sound_r16
  (hX : forall j b γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w b.(ind_sort))
  γ t t' : mvp_nokb rest tg md t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof. intros; eapply tau_nok_sound_r16_mt; eassumption. Qed.

Lemma tau_wfct_wfm (P : kername -> bool) k t : (forall c, c <> tg -> P c) -> mvp_wfct tg k t -> wfm P k t.
Proof. intros; eapply tau_wfct_wfm_mt; eassumption. Qed.

Lemma tau_wfct_wfc k t : mvp_wfct tg k t -> mvp_wfc k t.
Proof. intros; eapply tau_wfct_wfc_mt; eassumption. Qed.

Lemma tau_ne_tg (c : kername) : c <> tg -> negb (c == tg).
Proof. intros; eapply tau_ne_tg_mt; eassumption. Qed.

Lemma tau_dctx_sat γ Dl : (forall i B ρ, nth_error Dl i = Some B -> γ i ∈ interp g0 v ρ B) ->
  sat_ctx g0 v γ (mvp_dctx rest Dl).
Proof. intros; eapply tau_dctx_sat_mt; eassumption. Qed.

Lemma tau_dom_g0 Dl i B ρ γ : nth_error (mvp_dpre tg Dl) i = Some B ->
  (forall i B, nth_error Dl i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  γ i ∈ interp g0 v ρ B.
Proof. intros; eapply tau_dom_g0_mt; eassumption. Qed.

Lemma tau_nok_sound_r17
  (hX : forall j b γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w b.(ind_sort))
  Dl γ t t' : (forall i B, nth_error Dl i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  mvp_nokdb_r17 rest tg md Dl t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof. intros; eapply tau_nok_sound_r17_mt; eassumption. Qed.

Lemma tau_dctx_sat_app γ Dl Γt : sat_ctx g0 v (fun n => γ (#|Dl| + n)) Γt ->
  (forall i B ρ, nth_error Dl i = Some B -> γ i ∈ interp g0 v ρ B) ->
  sat_ctx g0 v γ (mvp_dctx rest Dl ++ Γt).
Proof. intros; eapply tau_dctx_sat_app_mt; eassumption. Qed.

Lemma tau_nok_sound
  (hX : forall j b γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w b.(ind_sort))
  (P : nat -> ZFSet)
  (hXP : forall n j b γ, (forall i, γ (n + i) ≡ P i) -> nth_error md.(ind_bodies) j = Some b ->
     interp g' w γ (mvp_hole_ref tg md n j) ∈ interp_sort w b.(ind_sort))
  (hPs : forall γ, forallb is_assumption md.(ind_params) -> forallb (fun d => closedu 0 d.(decl_type)) md.(ind_params) ->
     (forall i, γ i ≡ P i) -> sat_ctx gt v γ md.(ind_params))
  Dl γ t t' : (forall i B, nth_error Dl i = Some B -> mvp_wfc 0 B = true -> γ i ∈ interp g' w junk B) ->
  (forall i, γ (#|Dl| + i) ≡ P i) ->
  mvp_nokdb rest tg md Dl t t' = true -> interp g' w γ t ≡ interp g' w γ t'.
Proof. intros; eapply tau_nok_sound_mt; eassumption. Qed.

Lemma tau_target_npars : mt.(ind_npars) = np.
Proof. by rw /mt /= /mvp_params List.length_rev length_map. Qed.

(** Thin instances of the run 143 key-argument chain at the compiled block. *)
Definition tau_mt_body_c := mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md.
Ltac tau_thin_c := first [eassumption | exact tau_target_npars | reflexivity | exact tau_mt_body_c | (intros; reflexivity)].
Lemma tau_hole_inv m ui a p : mvp_hole_arg_mb rest tg md m ui a p = true ->
  exists j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md m j] 0 a0 /\
    tau_free tg 1 a0 = true.
Proof. intros; eapply tau_hole_inv_mt; tau_thin_c. Qed.

Lemma tau_subst_ind_hole k H a0 ind u args : tau_free tg (S k) a0 = true ->
  subst [H] k a0 = tInd ind u args -> ind.(inductive_mind) = tg -> lift0 k H = tInd ind u args.
Proof. intros; eapply tau_subst_ind_hole_mt; tau_thin_c. Qed.

Lemma tau_hole_not_copy m ui a p J u args : mvp_hole_arg_mb rest tg md m ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_hole_not_copy_mt; tau_thin_c. Qed.

Lemma tau_hole_not_lamcopy m ui a p na sA sS A B J u args : mvp_hole_arg_mb rest tg md m ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof. intros; eapply tau_hole_not_lamcopy_mt; tau_thin_c. Qed.

Lemma tau_hole_of_mb m ui a p : mvp_hole_arg_mb rest tg md m ui a p = true ->
  tau_hole_arg Σt tg mt φ m ui a p.
Proof. intros; eapply tau_hole_of_mb_mt; tau_thin_c. Qed.

Lemma tau_hole_p_typed capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  exists j b a0, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md #|capsk| j] 0 a0 /\
    closedu 0 a0 /\ mvp_sort_free b.(ind_sort) /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg (S #|mvp_hole_pctx md capsk|) a0 = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk ,, mvp_hole_decl b.(ind_sort) |- a0 : lift0 1 (subst_instance ui p.(decl_type)) ∥.
Proof. intros; eapply tau_hole_p_typed_mt; tau_thin_c. Qed.

Lemma tau_hole_p_inv capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  exists j b a0 K, nth_error md.(ind_bodies) j = Some b /\ a = subst [mvp_hole_ref tg md #|capsk| j] 0 a0 /\
    tau_free tg K a0 = true.
Proof. intros; eapply tau_hole_p_inv_mt; tau_thin_c. Qed.

Lemma tau_subst_ind_hole_g K k H a0 ind u args : tau_free tg K a0 = true ->
  subst [H] k a0 = tInd ind u args -> ind.(inductive_mind) = tg -> lift0 k H = tInd ind u args.
Proof. intros; eapply tau_subst_ind_hole_g_mt; tau_thin_c. Qed.

Lemma tau_hole_p_not_copy capsk ui a p J u args : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_hole_p_not_copy_mt; tau_thin_c. Qed.

Lemma tau_hole_p_not_lamcopy capsk ui a p na sA sS A B J u args : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof. intros; eapply tau_hole_p_not_lamcopy_mt; tau_thin_c. Qed.

Lemma tau_open_typed capsk ui a p : mvp_open_arg_mb rest md capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof. intros; eapply tau_open_typed_mt; tau_thin_c. Qed.

Lemma tau_open_not_copy capsk ui a p J u args : mvp_open_arg_mb rest md capsk ui a p = true ->
  a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_open_not_copy_mt; tau_thin_c. Qed.

Lemma tau_open_not_lamcopy capsk ui a p na sA sS A B J u args : mvp_open_arg_mb rest md capsk ui a p = true ->
  a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof. intros; eapply tau_open_not_lamcopy_mt; tau_thin_c. Qed.

Lemma tau_open_g_typed ue (hue : mvp_ue_ok ue (global_levels univs)) (cv : context -> Sort.t -> term -> term -> bool)
    (hcvs : NestedMvpConv.mvp_cv_sound (Σr, φ) cv) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_spec ue rest md cv b capsk ui a p ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof. intros; eapply tau_open_g_typed_mt; tau_thin_c. Qed.

Lemma tau_open_i_typed ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_wb ue rest md b capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof. intros; eapply tau_open_i_typed_mt; tau_thin_c. Qed.

Lemma tau_open_d_typed ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p :
    mvp_open_arg_db ue rest md b capsk ui a p = true ->
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥.
Proof. intros; eapply tau_open_d_typed_mt; tau_thin_c. Qed.

Lemma tau_open_d_not_copy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p J u args :
  mvp_open_arg_db ue rest md b capsk ui a p = true -> a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_open_d_not_copy_mt; tau_thin_c. Qed.

Lemma tau_open_d_not_lamcopy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p na sA sS A B J u args :
  mvp_open_arg_db ue rest md b capsk ui a p = true -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof. intros; eapply tau_open_d_not_lamcopy_mt; tau_thin_c. Qed.

Lemma tau_open_i_not_copy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p J u args :
  mvp_open_arg_wb ue rest md b capsk ui a p = true -> a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_open_i_not_copy_mt; tau_thin_c. Qed.

Lemma tau_open_i_not_lamcopy ue (hue : mvp_ue_ok ue (global_levels univs)) (b : bool) (hb : b = true -> use_sprop = false) capsk ui a p na sA sS A B J u args :
  mvp_open_arg_wb ue rest md b capsk ui a p = true -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof. intros; eapply tau_open_i_not_lamcopy_mt; tau_thin_c. Qed.

Lemma tau_hole_x_not_copy capsk ui a p J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_hole_x_not_copy_mt; tau_thin_c. Qed.

Lemma tau_hole_x_not_lamcopy capsk ui a p na sA sS A B J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> a = tLambda na sA sS A B (tInd (mkInd tg J) u args) -> False.
Proof. intros; eapply tau_hole_x_not_lamcopy_mt; tau_thin_c. Qed.

Lemma tau_params_context : forallb is_assumption md.(ind_params) ->
  nested_binders_context (mvp_params md) = md.(ind_params).
Proof. intros; eapply tau_params_context_mt; tau_thin_c. Qed.

Lemma tau_hole_p_of_mb capsk ui a p : mvp_hole_arg_p_mb rest tg md capsk ui a p = true ->
  tau_hole_p_arg Σt tg mt φ #|capsk| (map nb_type capsk) ui a p.
Proof. intros; eapply tau_hole_p_of_mb_mt; tau_thin_c. Qed.

Lemma tau_open_of_typed capsk ui a p :
    closedu 0 a /\
    closedu 0 (subst_instance ui p.(decl_type)) /\ tau_free tg 0 (subst_instance ui p.(decl_type)) = true /\
    forallb is_assumption (mvp_hole_pctx md capsk) /\ forallb (fun d => closedu 0 d.(decl_type)) (mvp_hole_pctx md capsk) /\
    tau_free tg #|mvp_hole_pctx md capsk| a = true /\
    ∥ (Σr, φ) ;;; mvp_hole_pctx md capsk |- a : subst_instance ui p.(decl_type) ∥ ->
  tau_open_arg Σt tg mt φ #|capsk| (map nb_type capsk) ui a p.
Proof. intros; eapply tau_open_of_typed_mt; tau_thin_c. Qed.

Lemma tau_open_of_mb capsk ui a p : mvp_open_arg_mb rest md capsk ui a p = true ->
  tau_open_arg Σt tg mt φ #|capsk| (map nb_type capsk) ui a p.
Proof. intros; eapply tau_open_of_mb_mt; tau_thin_c. Qed.

Lemma tau_free_of_dom ue (hue : mvp_ue_ok ue (global_levels univs)) A s :
  mvp_dom_wb ue rest A s = true -> tau_free tg 0 A = true.
Proof. intros; eapply tau_free_of_dom_mt; tau_thin_c. Qed.

Lemma tau_tele_ok_of ue (hue : mvp_ue_ok ue (global_levels univs)) T s :
  mvp_tele_wb ue rest T s = true -> tau_tele_ok Σt φ ue T s.
Proof. intros; eapply tau_tele_ok_of_mt; tau_thin_c. Qed.

Lemma tau_lamn_of_spec ue (hue : mvp_ue_ok ue (global_levels univs)) capsk Δ a T :
  mvp_clamn_spec ue rest tg md capsk Δ a T -> tau_lamn Σt tg mt φ ue (#|Δ| + #|capsk|) a T.
Proof. intros; eapply tau_lamn_of_spec_mt; tau_thin_c. Qed.

Lemma tau_arg_r14_of_capb ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  p.(decl_body) = None -> mvp_arg_r14_capb ue rest tg md kn capsk ui a p = true ->
  tau_arg_r14 Σt tg mt φ #|capsk| (map nb_type capsk) ue ui a p.
Proof. intros; eapply tau_arg_r14_of_capb_mt; tau_thin_c. Qed.

Lemma tau_lamn_upc ue q t sT s0 x : mvp_upc ue t sT = Some (s0, x) ->
  tau_lamn Σt tg mt φ ue q x (tSort s0) -> tau_lamn Σt tg mt φ ue q t (tSort sT).
Proof. intros; eapply tau_lamn_upc_mt; tau_thin_c. Qed.

Lemma tau_lamn_of_upcopy ue capsk ui a p : mvp_upcopy_arg_mb ue rest tg md kn capsk ui a p = true ->
  tau_lamn Σt tg mt φ ue #|capsk| a (subst_instance ui p.(decl_type)).
Proof. intros; eapply tau_lamn_of_upcopy_mt; tau_thin_c. Qed.

Lemma tau_lamn_of_lamupx ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  mvp_lamupx_arg_mb ue rest tg md kn capsk ui a p = true ->
  tau_lamn Σt tg mt φ ue #|capsk| a (subst_instance ui p.(decl_type)).
Proof. intros; eapply tau_lamn_of_lamupx_mt; tau_thin_c. Qed.

Lemma tau_lamn_of_lamupc ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  mvp_lamupc_arg_mb ue rest tg md kn capsk ui a p = true ->
  tau_lamn Σt tg mt φ ue #|capsk| a (subst_instance ui p.(decl_type)).
Proof. intros; eapply tau_lamn_of_lamupc_mt; tau_thin_c. Qed.

Lemma tau_arg_of_capb ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p :
  p.(decl_body) = None -> mvp_arg_capb ue rest tg md kn capsk ui a p = true ->
  tau_arg_g Σt tg mt φ #|capsk| (map nb_type capsk) ue ui a p.
Proof. intros; eapply tau_arg_of_capb_mt; tau_thin_c. Qed.

Lemma tau_free_strip_copy k a J u args : tau_free tg k a = true -> mvp_strip_up a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_free_strip_copy_mt; tau_thin_c. Qed.

Lemma tau_subst_strip_hole K k H a0 J u args : tau_free tg K a0 = true ->
  mvp_strip_up (subst [H] k a0) = tInd (mkInd tg J) u args -> mvp_strip_up (lift0 k H) = tInd (mkInd tg J) u args.
Proof. intros; eapply tau_subst_strip_hole_mt; tau_thin_c. Qed.

Lemma tau_hole_x_not_upcopy capsk ui a p J u args : mvp_hole_x_mb rest tg md capsk ui a p = true ->
  #|md.(ind_bodies)| <= J -> mvp_strip_up a = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_hole_x_not_upcopy_mt; tau_thin_c. Qed.

Lemma tau_capb_upcopy_only ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui a p J u args :
  mvp_noup a = false -> mvp_strip_up a = tInd (mkInd tg J) u args -> #|md.(ind_bodies)| <= J ->
  mvp_arg_capb ue rest tg md kn capsk ui a p = true -> mvp_upcopy_arg_mb ue rest tg md kn capsk ui a p = true.
Proof. intros; eapply tau_capb_upcopy_only_mt; tau_thin_c. Qed.

Lemma tau_free_lam_strip_copy k na sA sS A B b J u args :
  tau_free tg k (tLambda na sA sS A B b) = true -> mvp_strip_up b = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_free_lam_strip_copy_mt; tau_thin_c. Qed.

Lemma tau_hole_subst_not_lamup K m j a0 na sA sS A B b J u args :
  j < #|md.(ind_bodies)| -> #|md.(ind_bodies)| <= J -> tau_free tg K a0 = true ->
  tLambda na sA sS A B b = subst [mvp_hole_ref tg md m j] 0 a0 -> mvp_strip_up b = tInd (mkInd tg J) u args -> False.
Proof. intros; eapply tau_hole_subst_not_lamup_mt; tau_thin_c. Qed.

Lemma tau_capb_lamup_only ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui p na sA sS A B b J u args :
  mvp_noup b = false -> mvp_strip_up b = tInd (mkInd tg J) u args -> #|md.(ind_bodies)| <= J ->
  mvp_arg_capb ue rest tg md kn capsk ui (tLambda na sA sS A B b) p = true ->
  mvp_lamupx_arg_mb ue rest tg md kn capsk ui (tLambda na sA sS A B b) p = true.
Proof. intros; eapply tau_capb_lamup_only_mt; tau_thin_c. Qed.

Lemma tau_args_of_capb ue (hue : mvp_ue_ok ue (global_levels univs)) capsk k cmd : forallb is_assumption cmd.(ind_params) ->
  mvp_args_r11_capb ue rest tg md kn capsk k cmd = true ->
  Forall2 (tau_arg_g Σt tg mt φ #|capsk| (map nb_type capsk) ue k.1.2) k.2 (List.rev cmd.(ind_params)).
Proof. intros; eapply tau_args_of_capb_mt; tau_thin_c. Qed.

Lemma tau_dargs_of_go ue (hue : mvp_ue_ok ue (global_levels univs)) capsk ui : forall args ps prev safe,
  (forall j, j < #|prev| -> nth j safe false = true -> tau_dsafe tg (nth j prev (tRel 0))) -> #|safe| = #|prev| ->
  mvp_dargs_go ue rest tg md kn capsk ui prev safe args ps = true ->
  tau_dargs Σt tg mt φ #|capsk| (map nb_type capsk) ue ui prev args ps.
Proof. intros; eapply tau_dargs_of_go_mt; tau_thin_c. Qed.

Lemma tau_key_args_of_capb ue (hue : mvp_ue_ok ue (global_levels univs)) capsk k cmd : forallb is_assumption cmd.(ind_params) ->
  mvp_args_capb ue rest tg md kn capsk k cmd = true ->
  tau_key_args Σt tg mt φ #|capsk| (map nb_type capsk) ue k.1.2 k.2 (List.rev cmd.(ind_params)).
Proof. intros; eapply tau_key_args_of_capb_mt; tau_thin_c. Qed.


(** G6b: a container occurrence with captures denotes the value-indexed copy
    it is compiled to, at the values of its captured fields. *)
Lemma tau_container_field_transfer_core g q t ind k Bs Es :
  mvp_occurrence rest kn tg md g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q t| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q t))) ∅ ∈ interp gt w junk B) ->
  (forall cmd, mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true) ->
  (forall cmd b j, mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) ->
  (forall ind0 u args a n t', t = tInd ind0 u args -> In a (firstn (mvp_ind_npars rest ind0 args) args) ->
     mvp_inner_view rest kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q t))))
          (mvp_abstract (mvp_occ_captures rest q t) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q t))))
       (mvp_arg_c rest kn tg md g q (mvp_occ_captures rest q t) a)) ->
  interp g' w Es (nested_map_names (mvp_rename kn tg) t) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin htg hl fit hγ caplen csfit cert capscopies hinner.
  rw /mvp_original_field hocc.
  move: hocc. rw /mvp_occurrence. destruct (mvp_iocc rest kn t) eqn:hn; [|discriminate]. destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  have hinner' := fun a n t' => hinner _ _ _ a n t' eq_refl. clear hinner. rename hinner' into hinner.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hic & hnp' & hlen' & _ & _ & hneq').
  (* G7b-2: every field free in a key argument is captured ((c') collection). *)
  have hcomp := fun i => proj2 (mvp_occ_captures_spec rest q ind0 ui args i).
  have hcin := fun i => proj1 (mvp_occ_captures_spec rest q ind0 ui args i).
  remember (mvp_occ_captures rest q (tInd ind0 ui args)) as occ eqn:eocc. clear eocc.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  rw /mvp_occ_indices.
  rw ?hnp' in hin caplen csfit cert capscopies hcomp hcin hinner |- *.
  set (P := firstn (ind_npars cdecl) args) in *.
  set (I := skipn (ind_npars cdecl) args).
  have hsplit : args = P ++ I by rw /P /I firstn_skipn.
  have hPl : #|P| = ind_npars cdecl by rw /P length_firstn; lia.
  have hics := proj1 (mvp_icontainer_spec _) hic.
  have count := ics_count _ hics. have hpar0 := ics_parameters _ hics.
  have hass : forallb is_assumption (ind_params cdecl) by apply/forallb_assumption_spec.
  have ishc : iblock_shape cdecl xpredT := mvp_icontainer_iblock_shape cdecl xpredT hic.
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set (k2 := map (fun a => mvp_arg_c rest kn tg md g q occ a) P) in *.
  have hcmd : mvp_container rest (C, ui, k2) = Some cdecl by apply mvp_container_lookup; [exact hlk|apply mvp_icontainer_noletb; assumption].
  specialize (cert _ hcmd).
  set (capsk := mvp_key_caps rest kn tg md (C, ui, k2)) in *.
  destruct (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd) as (cu & hargs & _).
  cbn [fst snd] in hargs, cert, cu.
  set (ue := mvp_key_ue rest kn (C, ui, k2) cdecl tg md) in *.
  have hlv := keys_levels _ _ hin hcmd.
  have hueg : mvp_ue_ok ue (global_levels univs) := mvp_key_ue_ok rest kn _ cdecl tg md _ hlv.
  have hue : mvp_ue_ok ue (global_ext_levels (Σt, φ)).
  { apply mvp_key_ue_ok. intros lv hlv0. apply LevelSet.union_spec. right. exact (hlv lv hlv0). }
  have htel : mvp_cap_tel_wb ue rest mvp_wx capsk = true := mvp_args_capb_telescope ue rest tg md kn _ _ _ hargs.
  have capfree := tau_caps_free ue hueg capsk htel.
  have hF2 := tau_key_args_of_capb ue hueg capsk (C, ui, k2) cdecl hass hargs. cbn [fst snd] in hF2.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have dt : declared_minductive Σt tg mt by (rw /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rw -mono; reflexivity).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rw eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have dc : declared_minductive Σt C cdecl.
  { rw /declared_minductive /lookup_env /=. right. exact (lookup_global_Some_if_In _ _ _ hlk). }
  have instc : consistent_instance_ext (Σt, φ) (ind_universes cdecl) ui.
  { have h0 := keys_consistent _ _ hin hcmd. cbn [fst snd] in h0. rw mono in h0.
    have h1 : consistent_instance_ext (Σt, Monomorphic_ctx) (ind_universes cdecl) ui.
    { refine (weakening_env_consistent_instance _ _ _ _ _ _ h0).
      apply strictly_extends_decls_extends_subrel. split; cbn; try reflexivity.
      exists [(tg, InductiveDecl mt)]. reflexivity. }
    exact (consistent_instance_ext_mono_ext Σt φ _ ui h1). }
  set (m := #|capsk|) in *.
  set (cs := map Es (List.rev occ)) in *.
  have csl : #|cs| = m by rw /cs length_map List.length_rev.
  have ctl : #|map nb_type capsk| = m by rw length_map.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  pose (Ecap := tau_cap_env gt mt v [] m Bs cs).
  pose (Ks := map (interp g' w Ecap) k2).
  have hlen : #|k2| = ind_npars cdecl by rw /k2 length_map.
  have hKs : #|Ks| = ind_npars cdecl by rw /Ks length_map.
  assert (fitK : pars_fit gt cdecl (subst_instance_valuation ui v) Ks).
  { exact (tau_key_pars_fit_any Σt wfr eq_refl gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid m _ Bs cs
      ctl csl Bsl fit capfree csfit ue hue ui cu cdecl k2 count hF2). }
  set (J := #|ind_bodies md| + (mvp_base rest kn tg md (C, ui, k2) + b)).
  have hnth : nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b = Some J.
  { rw /mvp_copy_indices nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies cdecl|); [|lia]. cbn. intros _. f_equal. rw /J. lia. }
  assert (hpen : forall i, i < ind_npars cdecl ->
     penv gt (subst_instance_valuation ui v) cdecl Ks i ≡ interp g' w Ecap (nth i (List.rev k2) (tRel 0))).
  { intros i hi. unfold penv, ptel.
    have hKl : #|Ks| = #|ind_params cdecl| by rw hKs count.
    have hi' : i < #|ind_params cdecl| by rw count.
    refine (trans (tenv_assumption_context gt _ cdecl.(ind_params) junk Ks (bodies_assumption_context _ hpar0) hKl i hi') _).
    rw /Ks -map_rev.
    rw (nth_indep _ ∅ (interp g' w Ecap (tRel 0))); [rw length_map List.length_rev; lia|].
    rw (map_nth (interp g' w Ecap)). reflexivity. }
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  assert (hXs : forall j bj γ, md.(ind_params) = [] -> nth_error md.(ind_bodies) j = Some bj ->
     interp g' w γ (mvp_hole_ref tg md 0 j) ∈ interp_sort w bj.(ind_sort)).
  { intros j bj γ hp hbj.
    have hbt := mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md j bj hbj.
    assert (hE : forall i, Ecap (m + i) ≡ penv gt w mt Bs i).
    { intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (m + i) m); [lia|].
      replace (m + i - m) with i by lia. reflexivity. }
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid Bs Bsl fit
      Ecap m j _ hE hbt.
    cbn [ind_sort nested_declaration_body mvp_original_body] in hs.
    move: hs. rw hnpt /np hp /mvp_hole_ref hp /mvp_instance eu mono. cbn. exact (fun x => x). }
  assert (hXP : forall n j bj γ, (forall i, γ (n + i) ≡ penv gt w mt Bs i) -> nth_error md.(ind_bodies) j = Some bj ->
     interp g' w γ (mvp_hole_ref tg md n j) ∈ interp_sort w bj.(ind_sort)).
  { intros n j bj γ hE hbj.
    have hbt := mvp_compile_original_body (ft:=ft) (hxf:=hxf) rest kn tg md j bj hbj.
    have hs := tau_direct_small Σt wfr eq_refl gt hgt tg mt caps nopi sht modeled dt φ [] instt v valid Bs Bsl fit
      γ n j _ hE hbt.
    cbn [ind_sort nested_declaration_body mvp_original_body] in hs.
    have e : tInd (mkInd tg j) (abstract_instance mt.(ind_universes)) (container_args (ind_npars mt) n) = mvp_hole_ref tg md n j.
    { rw /mvp_hole_ref tau_target_npars. reflexivity. }
    rw -e. exact hs. }
  assert (hPs : forall γ, forallb is_assumption md.(ind_params) -> forallb (fun d => closedu 0 d.(decl_type)) md.(ind_params) ->
     (forall i, γ i ≡ penv gt w mt Bs i) -> sat_ctx gt v γ md.(ind_params)).
  { intros γ ha hcu hγp.
    have emt : mt.(ind_params) = md.(ind_params).
    { rw /mt. cbn [mvp_compile nested_declaration_block ind_params]. exact (tau_params_context ha). }
    assert (hts : tsat gt w (List.rev md.(ind_params)) junk Bs).
    { pose proof fit as fit0. destruct fit0 as [_ fit1]. rw firstn_all2 in fit1; [lia|]. unfold ptel in fit1. rw emt in fit1. exact fit1. }
    have hall : Forall (fun d => d.(decl_body) = None /\ closedu 0 d.(decl_type)) md.(ind_params).
    { apply Forall_forall. intros d hd. split; [|exact (proj1 (forallb_forall _ _) hcu d hd)].
      have := proj1 (forallb_forall _ _) ha d hd. rw /is_assumption. by destruct (decl_body d). }
    refine (tau_tsat_sat_ctx_g gt hgt [] v _ γ Bs hall hts _).
    intros i. refine (trans (hγp i) _). unfold penv, ptel. rw emt. reflexivity. }
  pose proof (tb := tau_icopies_corr gt hgt tg mt caps nopi sht C cdecl xpredT v ui [] cu utl _ m k2 _ Ks Bs cs
    hlen ctl csl Bsl capfree csfit hpen
    (mvp_beta_xokw ue rest) (fun D X γ x A hD h => tau_xokw_mem ue hueg [] D X γ x A hD h) (mvp_nokdb rest tg md) (tau_nok_sound hXs (penv gt w mt Bs) hXP hPs) blk cert).
  have cc : forall b' j', nth_error (mvp_copy_indices rest kn tg md (C, ui, k2) cdecl) b' = Some j' -> caps j' = m.
  { intros b' j' h. exact (capscopies cdecl b' j' hcmd h). }
  pose (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  pose proof (e4 := tau_copy_realization Σt gt modeled wfr eq_refl C cdecl xpredT ishc tg mt xpredT sht dt φ v valid ui (container_model_decl Σt gt modeled C cdecl dc φ ui instc v valid)
    [] instt caps nopi _ m Ks Bs cs cc csl hKs fitK Bsl fit b J Is tb hnth).
  have hok := rm_ok _ _ modeled.
  assert (e3u : forall ind l, g_ind gt ind ui w l ≡ g_ind gt ind ui v l).
  { intros ind l. destruct hok as [_ [hi _]]. apply (hi ind ui ui w v l). split; [reflexivity|]. intros i.
    rw -subst_instance_universe_val'. f_equal.
    destruct (nth_in_or_default i ui Universe.zero) as [hui| ->]; [|apply closedu_subst_instance_universe; reflexivity].
    apply closedu_subst_instance_universe. move/forallb_forall: cu. now apply. }
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C.
    move: ftg => /fresh_global_iff_lookup_global_None. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rw /mvp_rename. move: hneq. by case: eqb_spec. }
  have hinst : mvp_instance md = [] by rw /mvp_instance mono.
  cbn [nested_field_target fst snd]. rw hinst mvp_originals_length.
  cbn [nested_map_names].
  change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rw /nested_map_inductive /= hrn.
  rw hmi.
  assert (eS : interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
    ≡ iblock_original gt C b ui v Ks Is).
  { cbn [interp]. unfold g' at 1, tau_target_genv_at. cbn [g_ind inductive_mind inductive_ind]. rw hCt.
    unfold iblock_original.
    refine (trans (e3u _ _) _).
    rw {1}hsplit !map_app. fold Is.
    apply (fequal (fun l => g_ind gt (mkInd C b) ui v (l ++ Is))).
    rw /Ks /k2 !map_map. apply ST.map_eqS. intros a ha. cbv beta.
    assert (habs : forall X, (forall i, i < q -> noccur_between i 1 X) ->
      interp g' w Es X ≡ interp g' w Ecap (mvp_abstract occ q X)).
    { intros X hX. apply interp_abstract.
      - intros i hi _. exact (hX i hi).
      - intros i hin' hi. unfold Ecap, tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
        destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
        rw /cs -map_rev List.rev_involutive.
        rw (nth_indep _ ∅ (Es 0)); [rw length_map; lia|].
        rw (map_nth Es). rw mvp_cap_index_nth; [exact hin'|]. reflexivity.
      - intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
        assert (e : #|occ| + i - m = i) by lia. rw e. exact (sym (hγ i)). }
    destruct (mvp_inner_view rest kn q a) as [[n' t']|] eqn:einn; [exact (hinner a n' t' ha einn habs)|].
    have -> : mvp_arg_c rest kn tg md g q occ a = nested_map_names (mvp_rename kn tg) (mvp_abstract occ q a)
      by rw /mvp_arg_c einn.
    rw mvp_abstract_rename.
    apply interp_abstract.
    - intros i hi hni. rw noccur_between_nested_map_names.
      destruct (noccur_between i 1 a) eqn:hna; [reflexivity|].
      exfalso. apply hni. apply hcomp. split; [exact hi|]. exists a. split; [exact ha|exact hna].
    - intros i hin' hi. unfold Ecap, tau_cap_env. have hlt := mvp_cap_index_lt occ i hin'.
      destruct (Nat.ltb_spec (mvp_cap_index occ i) m) as [_|]; [|lia].
      rw /cs -map_rev List.rev_involutive.
      rw (nth_indep _ ∅ (Es 0)); [rw length_map; lia|].
      rw (map_nth Es). rw mvp_cap_index_nth; [exact hin'|]. reflexivity.
    - intros i. unfold Ecap, tau_cap_env. destruct (Nat.ltb_spec (#|occ| + i) m); [lia|].
      assert (e : #|occ| + i - m = i) by lia. rw e. exact (sym (hγ i)). }
  refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q Es J
    (map tRel (List.rev occ) ++ map (nested_map_names (mvp_rename kn tg)) I) hγ).
  rw map_app map_map in h. apply sym.
  rw eu hnpt in h. exact h.
Qed.

(** Run 9, stage 2: an inner occurrence among the key arguments.  Its key is
    an inner key, the gate gives that the copy it refers to has no index, so
    the key has no capture; the core lemma applied to the inner occurrence
    itself then gives the value of the reference to its copy. *)
Lemma tau_firstn_in {A} n (l : list A) a : In a (firstn n l) -> In a l.
Proof. intros h. rw -(firstn_skipn n l). apply in_or_app. now left. Qed.

Lemma tau_forallb2_in_l {A B} (f : A -> B -> bool) l l' a : forallb2 f l l' = true -> In a l -> exists b, f a b = true.
Proof.
  induction l as [|x l IH] in l' |- *; [intros _ []|]. destruct l' as [|y l']; [discriminate|]. cbn.
  move=> /andP [h1 h2] [<-|hin]; [now exists y|exact (IH _ h2 hin)].
Qed.

Lemma tau_inner_occ_tInd a : mvp_inner_occ_h rest kn a = true -> exists ind u args, a = tInd ind u args.
Proof. rw /mvp_inner_occ_c /mvp_inner_occ_b. destruct mvp_gsw, mvp_sw; destruct a; try discriminate; intros _; eauto. Qed.

Lemma tau_src_occb_arg ind u args a : src_occb kn tg #|md.(ind_bodies)| (tInd ind u args) -> In a args ->
  src_occb kn tg #|md.(ind_bodies)| a.
Proof.
  rw /src_occb. move=> /andP [h1 h2] ha. move: h1 h2. cbn. move=> /andP [_ h1] /andP [_ h2].
  apply/andP; split; [exact (proj1 (forallb_forall _ _) h1 a ha)|exact (proj1 (forallb_forall _ _) h2 a ha)].
Qed.

Lemma tau_abstract_lam occ q na sA sS A B t : exists B' t'',
  mvp_abstract occ q (tLambda na sA sS A B t) = tLambda na sA sS (mvp_abstract occ q A) B' t''.
Proof. eexists _, _. reflexivity. Qed.

(** Run 37: the same with an inductive body, kept literal (so that
    [mvp_rewrap] of its body reduces). *)
Lemma tau_abstract_lam_ind occ q na sA sS A B ind u args : exists B' args',
  mvp_abstract occ q (tLambda na sA sS A B (tInd ind u args)) = tLambda na sA sS (mvp_abstract occ q A) B' (tInd ind u args').
Proof. eexists _, _. reflexivity. Qed.

Lemma tau_src_occb_lam na sA sS A B t : src_occb kn tg #|md.(ind_bodies)| (tLambda na sA sS A B t) ->
  src_occb kn tg #|md.(ind_bodies)| t.
Proof.
  rw /src_occb. cbn [no_ind_occ ind_occ_ok]. intros h.
  repeat match goal with H : is_true (_ && _) |- _ => move/andP: H => [? ?] end.
  apply/andP; split; assumption.
Qed.

Lemma tau_interp_lam_ext E E' na sA sS A A' B B' t t' :
  interp g' w E A ≡ interp g' w E' A' ->
  (forall x, interp g' w (scons x E) t ≡ interp g' w (scons x E') t') ->
  interp g' w E (tLambda na sA sS A B t) ≡ interp g' w E' (tLambda na sA sS A' B' t').
Proof.
  intros hA ht. cbn [interp]. destruct (Sort.is_propositional sS); [reflexivity|].
  apply lam_ext; [exact hA|]. intros x _. exact (ht x).
Qed.

(** Run 27: the same, the body comparison reading the bound value in the
    (second) domain. *)
Lemma tau_interp_lam_ext_mem E E' na sA sS A A' B B' t t' :
  interp g' w E A ≡ interp g' w E' A' ->
  (forall x, x ∈ interp g' w E' A' -> interp g' w (scons x E) t ≡ interp g' w (scons x E') t') ->
  interp g' w E (tLambda na sA sS A B t) ≡ interp g' w E' (tLambda na sA sS A' B' t').
Proof.
  intros hA ht. cbn [interp]. destruct (Sort.is_propositional sS); [reflexivity|].
  apply lam_ext; [exact hA|]. intros x hx. apply ht. exact (transpS (fun X => x ∈ X) hA hx).
Qed.

Lemma tau_inner_view_occ q a n t' : mvp_inner_view rest kn q a = Some (n, t') -> mvp_inner_occ_h rest kn t' = true.
Proof.
  intros einn.
  destruct (mvp_inner_view_inv _ _ _ _ _ _ einn) as [(_ & -> & h)|[(_ & h & _ & na & sA & sS & A & B & ->)|[(_ & -> & h)|(_ & h & _ & na & sA & sS & A & B & b & -> & ->)]]].
  - exact h.
  - destruct (mvp_lam_inner_occ_h_inv _ _ _ h) as (na1 & sA1 & sS1 & A1 & B1 & t1 & e & _ & _ & h1).
    injection e as _ _ _ _ _ <-. exact h1.
  - exact (proj2 (proj2 (mvp_upl_occ_h_inv _ _ _ h))).
  - destruct (mvp_lamup_occ_h_inv _ _ _ h) as [_ (na1 & sA1 & sS1 & A1 & B1 & t1 & e & _ & _ & _ & h1)].
    injection e as _ _ _ _ _ <-. exact h1.
Qed.


Lemma tau_forallb2_nth_r {A B} (f : A -> B -> bool) l l' p y : forallb2 f l l' = true -> nth_error l' p = Some y ->
  exists x, nth_error l p = Some x /\ f x y = true.
Proof.
  induction l as [|x l IH] in l', p |- *; destruct l' as [|y' l']; intros h hn; cbn in h; try discriminate.
  - destruct p; discriminate.
  - move/andP: h => [h1 h2]. destruct p as [|p]; cbn in hn.
    + injection hn as <-. now exists x.
    + exact (IH _ _ h2 hn).
Qed.

Lemma tau_cap_index_in cs i : In i cs -> mvp_cap_index cs i < #|cs| /\ nth (mvp_cap_index cs i) cs 0 = i.
Proof.
  induction cs as [|j cs IH]; [intros []|]. cbn. destruct (Nat.eqb_spec i j) as [->|hne].
  - intros _. split; [lia|reflexivity].
  - intros [->|hin]; [congruence|]. destruct (IH hin) as [h1 h2]. split; [lia|exact h2].
Qed.

(** Run 10: the captures of an inner occurrence are captures of the
    enclosing occurrence. *)
Lemma tau_inner_caps_sub q ind0 u args ind1 u1 args1 i :
  In (tInd ind1 u1 args1) (firstn (mvp_ind_npars rest ind0 args) args) ->
  In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [exact hq|]. exists (tInd ind1 u1 args1). split; [exact ha|].
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|reflexivity].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 39 (D1): the lifts of a lifted inner occurrence are transparent
    to the model ([interp] of [tUp _ _ A] is [interp] of [A]). *)
Lemma tau_interp_strip_names f gg vv EE a :
  interp gg vv EE (nested_map_names f a) ≡ interp gg vv EE (nested_map_names f (mvp_strip_up a)).
Proof. induction a; cbn [mvp_strip_up nested_map_names]; try reflexivity. exact IHa. Qed.

Lemma tau_interp_rewrap0 gg vv EE x r : interp gg vv EE (mvp_rewrap 0 x r) ≡ interp gg vv EE r.
Proof. induction x; cbn [mvp_rewrap]; try reflexivity. exact IHx. Qed.

(** Run 41: the lift source chosen by [mvp_lcs] is transparent too. *)
Lemma tau_interp_resrc gg vv EE c x : interp gg vv EE (mvp_resrc c x) ≡ interp gg vv EE x.
Proof.
  induction x; cbn [mvp_resrc]; try reflexivity.
  match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b) end; [reflexivity|exact IHx].
Qed.

Lemma tau_interp_lcs gg vv EE Σ0 kn0 tg0 md0 gl0 lc0 m t x : interp gg vv EE (mvp_lcs Σ0 kn0 tg0 md0 gl0 lc0 m t x) ≡ interp gg vv EE x.
Proof.
  rw /mvp_lcs. destruct lc0; [|reflexivity]. destruct mvp_lc_sort; [exact (tau_interp_resrc _ _ _ _ _)|].
  destruct gl0; [|reflexivity]. rw /mvp_lcl. destruct x; try reflexivity.
  match goal with |- context [mvp_noup ?b] => destruct (mvp_noup b) end; [reflexivity|].
  destruct mvp_lg_sort; [|reflexivity]. cbn [interp]. destruct (Sort.is_propositional _); [reflexivity|].
  apply lam_ext; [reflexivity|]. intros y _. exact (tau_interp_resrc _ _ _ _ _).
Qed.

Lemma tau_noccur_strip k n0 a : noccur_between k n0 (mvp_strip_up a) = noccur_between k n0 a.
Proof. induction a; cbn [mvp_strip_up noccur_between]; try reflexivity. exact IHa. Qed.

Lemma tau_src_occb_strip a : src_occb kn tg #|md.(ind_bodies)| a -> src_occb kn tg #|md.(ind_bodies)| (mvp_strip_up a).
Proof. induction a; cbn [mvp_strip_up]; try exact id. intros h. apply IHa. exact h. Qed.

Lemma tau_inner_caps_sub_strip q ind0 u args a ind1 u1 args1 i :
  In a (firstn (mvp_ind_npars rest ind0 args) args) -> mvp_strip_up a = tInd ind1 u1 args1 ->
  In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hsx hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [exact hq|]. exists a. split; [exact ha|].
  rw -tau_noccur_strip hsx.
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|reflexivity].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 11 (C4): a field captured under a lambda argument (index [S i] at
    depth [S q]) is captured by the enclosing occurrence (index [i]). *)
Lemma tau_inner_caps_sub_lam q ind0 u args na sA sS A B ind1 u1 args1 i :
  In (tLambda na sA sS A B (tInd ind1 u1 args1)) (firstn (mvp_ind_npars rest ind0 args) args) ->
  In (S i) (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [lia|]. exists (tLambda na sA sS A B (tInd ind1 u1 args1)). split; [exact ha|].
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|by rw !andb_false_r].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 49 (route G): the same under a lambda whose body is a lift chain
    over the occurrence. *)
Lemma tau_inner_caps_sub_lamup q ind0 u args na sA sS A B b ind1 u1 args1 i :
  In (tLambda na sA sS A B b) (firstn (mvp_ind_npars rest ind0 args) args) -> mvp_strip_up b = tInd ind1 u1 args1 ->
  In (S i) (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i (mvp_occ_captures rest q (tInd ind0 u args)).
Proof.
  intros ha hsx hi. apply mvp_occ_captures_spec in hi as [hq [a' [ha' hn]]].
  apply mvp_occ_captures_spec. split; [lia|]. exists (tLambda na sA sS A B b). split; [exact ha|].
  cbn [noccur_between]. rw -(tau_noccur_strip (S i) 1 b) hsx.
  cbn. apply tau_firstn_in in ha'. destruct (forallb _ args1) eqn:hf; [|by rw !andb_false_r].
  rw (proj1 (forallb_forall _ _) hf a' ha') in hn. discriminate.
Qed.

(** Run 39 (D1): the lifts rebuilt by [mvp_rewrap] at depth 0. *)
Lemma tau_rewrap_up x r : mvp_noup x = false ->
  mvp_noup (mvp_rewrap 0 x r) = false /\ mvp_strip_up (mvp_rewrap 0 x r) = mvp_strip_up r.
Proof.
  intros hx. split; [destruct x; try discriminate; reflexivity|]. clear hx.
  induction x; try reflexivity. cbn [mvp_rewrap mvp_strip_up]. assumption.
Qed.

Lemma tau_inner_copy_ref g q ind0 u args ind k a n t' ind' k' :
  mvp_occurrence rest kn tg md g q (tInd ind0 u args) = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  In a (firstn (mvp_ind_npars rest ind0 args) args) ->
  mvp_inner_view rest kn q a = Some (n, t') ->
  mvp_occurrence rest kn tg md g (n + q) t' = Some (ind', k') ->
  In k' (mvp_inner_keys rest kn tg md) ->
  #|mvp_occ_captures rest (n + q) t'| = #|mvp_key_caps rest kn tg md k'| /\
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
    (exists r c, nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) t')) p = Some (tRel (n + r)) /\
      nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r) = Some c /\
      r < #|mvp_key_caps rest kn tg md k| /\ B = c.(nb_type)) \/
    (* run 27 (C3): the capture is the lambda variable; run 51: its domain
       is stated free of the target ([tau_free]), lifts allowed *)
    (n = 1 /\ nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) t')) p = Some (tRel 0) /\
      exists na sA sS A B1 t1, a = tLambda na sA sS A B1 t1 /\
        tau_free tg 0 (nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A)) = true /\
        B = nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A))).
Proof.
  intros hocc hin ha einn ho0 hk'i.
  have hk' : In k' (mvp_keys rest kn tg md) by (apply mvp_dedup_complete, in_or_app; left; exact hk'i).
  have hio := tau_inner_view_occ _ _ _ _ einn.
  destruct (tau_inner_occ_tInd _ hio) as (ind1 & u1 & args1 & et'). subst t'.
  destruct (mvp_inner_occ_h_inv _ _ _ _ _ hio) as (cdecl' & body' & hlk' & hb' & hidx' & hlen').
  have ek' : k'.1.1 = inductive_mind ind1 /\ ind' = ind1.
  { destruct (mvp_occurrence_inv _ _ _ _ _ _ _ _ _ ho0) as (args' & e & hm & _).
    injection e as e1 _ _. subst ind1. split; [symmetry; exact hm|reflexivity]. }
  have hc' : mvp_container rest k' = Some cdecl' by rw -(proj1 ek') in hlk'; exact (mvp_occurrence_container _ _ _ _ _ _ _ _ _ _ ho0 hlk').
  move: hocc. rw /mvp_occurrence. destruct (mvp_iocc rest kn (tInd ind0 u args)) eqn:hn; [|discriminate].
  destruct (g <=? q) eqn:hgq; [|discriminate]. intros hocc. injection hocc as _ ek.
  destruct (mvp_iocc_split _ _ _ _ _ hn) as (cdecl & body & hlk & _ & hic & _).
  have hcmd : mvp_container rest k = Some cdecl by rw -ek; apply mvp_container_lookup; [exact hlk|apply mvp_icontainer_noletb; assumption].
  destruct (proj1 (mvp_copy_capb_spec rest kn tg md copy) _ _ hin hcmd) as (_ & hargs & _).
  pose proof (hueg := mvp_key_ue_ok rest kn k cdecl tg md _ (keys_levels k cdecl hin hcmd)).
  destruct (mvp_args_capb_in _ rest tg md kn _ _ _ (mvp_arg_c rest kn tg md g q (mvp_occ_captures rest q (tInd ind0 u args)) a) hargs) as [p hp].
  { rw -ek /=. apply in_map_iff. eexists; split; [reflexivity|exact ha]. }
  have hlt : lookup_global rest tg = None by (move: ftg => /fresh_global_iff_lookup_global_None; exact).
  have ho0k : mvp_occ_k rest kn tg md (mvp_inner_keys rest kn tg md) g (n + q) (tInd ind1 u1 args1) = Some (ind', k')
    by rw -mvp_occurrence_k; exact ho0.
  have hbody := mvp_compile_body (ft:=ft) (hxf:=hxf) rest kn tg md k' cdecl' (inductive_ind ind1) body' hk' hc' hb'.
  rw (mvp_base_inner rest kn tg md k' hk'i) -(proj2 ek') in hbody.
  set (B0 := nested_declaration_body _ _ _ _ _ _) in hbody.
  have hBi : List.rev B0.(ind_indices) = map nested_binder_decl (mvp_key_caps rest kn tg md k').
  { rw /B0. cbn. rw /nested_body_indices /nested_binders_context /NestedMvpCompile.mvp_copy_indices hidx' /= app_nil_r List.rev_involutive. reflexivity. }
  have hnil : mvp_key_caps rest kn tg md k' = [] -> mvp_occ_captures rest (n + q) (tInd ind1 u1 args1) = [] ->
    #|mvp_occ_captures rest (n + q) (tInd ind1 u1 args1)| = #|mvp_key_caps rest kn tg md k'| /\
    (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B -> (exists r c,
      nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) (tInd ind1 u1 args1))) p = Some (tRel (n + r)) /\
      nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r) = Some c /\
      r < #|mvp_key_caps rest kn tg md k| /\ B = c.(nb_type)) \/
    (n = 1 /\ nth_error (mvp_ref_idx n (mvp_occ_captures rest q (tInd ind0 u args)) (mvp_occ_captures rest (n + q) (tInd ind1 u1 args1))) p = Some (tRel 0) /\
      exists na sA sS A B1 t1, a = tLambda na sA sS A B1 t1 /\
        tau_free tg 0 (nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A)) = true /\
        B = nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A))).
  { intros -> ->. split; [reflexivity|]. intros [|pp] B0' hp'; discriminate. }
  move: hp. rw /mvp_arg_c einn. cbv beta iota. rw ho0k.
  destruct (mvp_inner_view_inv _ _ _ _ _ _ einn) as [(-> & _ & hio37)|[(-> & hli1 & hcn1 & na & sA & sS & A & B & ->)|[(-> & et3 & hU)|(-> & hg & hcn4 & na & sA & sS & A & B & b & -> & et4)]]];
    [rw mvp_arg_capb_orb /mvp_arg_r14_capb|rw mvp_arg_capb_orb /mvp_arg_r14_capb| | ].
  - rw mvp_lcs_occ; [exact hio37|reflexivity|].
    rw (mvp_rewrap_0_occ _ _ _ _ _ _ _ hio37). intros hp.
    (* Run 55: the argument is not a lambda (run 51 class) *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _); discriminate ea].
    (* Run 49: the argument is not a lambda *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupc_arg_mb_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _); discriminate ea].
    (* Run 43: the argument is not a telescope over an original body *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ hp) as [hp'|[_ hp']];
      [eapply mvp_clamn_arg_ib_not_copy; [exact hp'| |reflexivity]; lia
      |exact (tau_open_d_not_copy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ hp' eq_refl)]].
    (* Run 35 (N3): the argument is not an open term, which is free of
       the target *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; exact (tau_open_i_not_copy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ hp eq_refl)].
    (* Run 30 (S2): the argument is not a lift *)
    (* Run 39 (D1): the argument is not a lift *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; have hnu := mvp_upcopy_arg_mb_noup _ _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; have hnu := mvp_s2_arg_mb_noup _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; refine (tau_hole_x_not_copy _ _ _ _ _ _ _ hp _ eq_refl); lia].
    apply orb_prop in hp as [hp|hp]; [|exfalso; move: hp; by rw /mvp_lamccopyref_arg_mb].
    move: hp. rw /mvp_arg_r10_capb. intros hp. apply orb_prop in hp as [hp|hp].
    + move: hp. rw /mvp_arg_s5_capb mvp_arg_r9_capb_copyref; [exact hlt|lia|]. cbn [orb]. intros hp.
      destruct (orb_prop _ _ hp) as [hc|hc]; [|exfalso; move: hc; by rw /mvp_lamcopyref_arg_mb].
      destruct (mvp_copyref_arg_mb_inv rest tg md kn _ _ _ _ hc) as (j & b0 & ej & _ & hnth & _ & hix).
      have el := f_equal (fun t => match t with tInd _ _ l => #|l| | _ => 0 end) ej. cbn beta iota in el.
      rw length_app !mvp_params_at_length /mvp_ref_idx length_map List.length_rev /mvp_npars in el.
      injection ej as ej. subst j. rw hbody in hnth. injection hnth as <-.
      apply hnil.
      * rw hix in hBi. destruct (mvp_key_caps rest kn tg md k'); [reflexivity|discriminate].
      * destruct (mvp_occ_captures rest (0 + q) (tInd ind1 u1 args1)); [reflexivity|cbn in el; lia].
    + destruct (mvp_ccopyref_arg_mb_inv _ _ _ _ _ _ _ _ hp) as (j & b0 & rs & ej & _ & hnth & _ & _ & hty).
      injection ej as ej er. subst j. rw hbody in hnth. injection hnth as <-.
      apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
      rw hBi -ers in hty. split.
      * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
      * intros pp B hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
        injection hB as <-.
        destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
        destruct x as [r| | | | | | | | | | | | | | | | | | | ]; try discriminate.
        move: hf. rw /mvp_ccap_typeb. move=> /andP [hr hc].
        destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
        left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
        exact (eqb_eq _ _ hc).
  - destruct (tau_abstract_lam_ind (mvp_occ_captures rest q (tInd ind0 u args)) q na sA sS A B ind1 u1 args1) as (B' & args'' & eab).
    rw mvp_lcs_lam; [exact hli1|].
    rw /mvp_arg_old eab. cbn [nested_map_names mvp_rewrap]. intros hp.
    (* Run 55: the body of the argument is not a lift (run 51 class) *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _ & hnl & _);
      have eb := f_equal (fun t => match t with tLambda _ _ _ _ _ t0 => mvp_noup t0 | _ => true end) ea;
      cbn beta iota in eb; cbn [mvp_noup] in eb; rw hnl in eb; discriminate eb].
    (* Run 49: the body of the argument is not a lift *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_lamupc_arg_mb_inv _ _ _ _ _ _ _ _ _ hp) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ea & _ & hnl & _);
      have eb := f_equal (fun t => match t with tLambda _ _ _ _ _ t0 => mvp_noup t0 | _ => true end) ea;
      cbn beta iota in eb; cbn [mvp_noup] in eb; rw hnl in eb; discriminate eb].
    (* Run 43: nor a telescope over an original body *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp];
      destruct (mvp_clamn_arg_db_inv _ _ _ _ _ _ _ _ _ _ hp) as [hp'|[_ hp']];
      [eapply mvp_clamn_arg_ib_not_lamcopy; [exact hp'| |reflexivity]; lia
      |exact (tau_open_d_not_lamcopy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ _ _ _ _ _ hp' eq_refl)]].
    (* Run 35 (N3): nor an open term *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; exact (tau_open_i_not_lamcopy _ hueg _ mvp_px_ok _ _ _ _ _ _ _ _ _ _ _ _ hp eq_refl)].
    (* Run 30 (S2): the argument is not a lift *)
    (* Run 39 (D1): the argument is not a lift *)
    apply orb_prop in hp as [hp|hp]; [|exfalso; move/andP: hp => [_ hp]; have hnu := mvp_upcopy_arg_mb_noup _ _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; have hnu := mvp_s2_arg_mb_noup _ _ _ _ _ _ _ _ hp; discriminate hnu].
    apply orb_prop in hp as [hp|hp]; [|exfalso; refine (tau_hole_x_not_lamcopy _ _ _ _ _ _ _ _ _ _ _ _ hp _ eq_refl); lia].
    apply orb_prop in hp as [hp|hp].
    + move: hp. rw /mvp_arg_r10_capb. intros hp. apply orb_prop in hp as [hp|hp]; [|exfalso; move: hp; by rw /mvp_ccopyref_arg_mb].
      move: hp. rw /mvp_arg_s5_capb mvp_arg_r9_capb_lamcopyref; [exact hlt|lia|]. cbn [orb]. intros hp.
      destruct (orb_prop _ _ hp) as [hc|hc]; [exfalso; move: hc; by rw /mvp_copyref_arg_mb|].
      destruct (mvp_lamcopyref_arg_mb_inv _ _ _ _ _ _ _ _ _ hc) as (na0 & na' & sA0 & b & j & bd & A0 & ej & _ & _ & _ & _ & _ & _ & _ & _ & hnth & _ & hix).
      have el := f_equal (fun t => match t with tLambda _ _ _ _ _ (tInd _ _ l) => #|l| | _ => 0 end) ej. cbn beta iota in el.
      rw !length_app !mvp_params_at_length /mvp_ref_idx length_map List.length_rev in el.
      have ej' : j = #|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind')
        by (inversion ej; reflexivity).
      rw ej' hbody in hnth. injection hnth as <-.
      apply hnil.
      * rw hix in hBi. destruct (mvp_key_caps rest kn tg md k'); [reflexivity|discriminate].
      * destruct (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1)); [reflexivity|rw /mvp_npars in el; cbn in el; lia].
    + (* run 11 (C4): the captures of the body are earlier fields *)
      destruct (mvp_lamccopyref_arg_mb_inv _ _ _ _ _ _ _ _ _ hp) as (na0 & na' & sA0 & b & j & bd & A0 & rs & ej & _ & _ & _ & _ & _ & _ & _ & _ & hnth & _ & _ & hty).
      have ej1 := f_equal (fun t => match t with tLambda _ _ _ _ _ (tInd i _ _) => inductive_ind i | _ => 0 end) ej.
      have er := f_equal (fun t => match t with tLambda _ _ _ _ _ (tInd _ _ l) => l | _ => [] end) ej.
      cbn beta iota in ej1, er. cbn [inductive_ind] in ej1. rw -ej1 hbody in hnth. injection hnth as <-.
      apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
      rw hBi -ers in hty. split.
      * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
      * intros pp B0' hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
        injection hB as <-.
        destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
        destruct x as [[|r]| | | | | | | | | | | | | | | | | | | ]; try discriminate.
        { (* run 27 (C3): the lambda variable, at a closed target-free domain *)
          right. move: hf. rw /mvp_lccap_typeb => /andP [/andP [_ hwf] hA].
          have eA0 := f_equal (fun t => match t with tLambda _ _ _ A1 _ _ => A1 | _ => tRel 0 end) ej.
          cbn beta iota in eA0. rw -eA0 in hwf hA.
          split; [reflexivity|]. split; [exact hx|].
          exists na, sA, sS, A, B, (tInd ind1 u1 args1). split; [reflexivity|]. split; [exact (tau_wfct_wfm (fun c => negb (c == tg)) 0 _ tau_ne_tg hwf)|].
          exact (eqb_eq _ _ hA). }
        move: hf. rw /mvp_lccap_typeb /mvp_ccap_typeb. move=> /andP [hr hc].
        destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
        left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
        exact (eqb_eq _ _ hc).
  - (* Run 39 (D1): a lifted inner occurrence; the compiled argument is the
       lifted copy reference, accepted only by its own class *)
    intros hp.
    have hnu : mvp_noup a = false by exact (proj1 (proj2 (mvp_upl_occ_h_inv _ _ _ hU))).
    match type of hp with context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 (mvp_rewrap 0 ?x ?r)] =>
      destruct (tau_rewrap_up x r) as [hnu' hst]; [destruct a; try discriminate hnu; reflexivity|];
      (have hlu : mvp_lamup (mvp_rewrap 0 x r) = false
        by (move: hnu'; destruct (mvp_rewrap 0 x r); try reflexivity; discriminate));
      rw -(mvp_noup_lcs a1 a2 a3 a4 a5 a6 a7 a8) in hnu'; rw -(mvp_strip_up_lcs a1 a2 a3 a4 a5 a6 a7 a8 _ hlu) in hst end.
    cbn [mvp_strip_up] in hst.
    have hJ0 : #|md.(ind_bodies)| <= #|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind') by lia.
    have hupc3 := tau_capb_upcopy_only _ hueg _ _ _ _ _ _ _ hnu' hst hJ0 hp.
    destruct (mvp_upcopy_arg_mb_inv _ _ _ _ _ _ _ _ _ hupc3) as (s' & s0 & x3 & _ & _ & hupc & _ & hcc3).
    destruct (mvp_upc_strip _ _ _ _ _ hupc) as [ex _]. rw ex hst in hcc3.
    destruct (mvp_ccopyref_arg_mb_inv _ _ _ _ _ _ _ _ hcc3) as (j & b0 & rs & ej & _ & hnth & _ & _ & hty).
    injection ej as ej er. subst j. rw hbody in hnth. injection hnth as <-.
    apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
    rw hBi -ers in hty. split.
    * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
    * intros pp B hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
      injection hB as <-.
      destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
      destruct x as [r| | | | | | | | | | | | | | | | | | | ]; try discriminate.
      move: hf. rw /mvp_ccap_typeb. move=> /andP [hr hc].
      destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
      left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
      exact (eqb_eq _ _ hc).
  - (* Run 49 (route G): a lambda over a lifted inner occurrence; the
       compiled argument is the lambda over the lifted copy reference,
       accepted only by its own class.  Its captures are read as in the
       run 11 (C4) case. *)
    have hnb : mvp_noup b = false.
    { destruct (mvp_lamup_occ_h_inv _ _ _ hg) as [_ (na1 & sA1 & sS1 & A1 & B1 & t1 & e1 & _ & _ & hn1 & _)].
      injection e1; intros; subst. exact hn1. }
    have hstg : forall x0 r0, mvp_strip_up (mvp_rewrap 0 x0 r0) = mvp_strip_up r0.
    { intros x0 r0. induction x0; try reflexivity. cbn [mvp_rewrap mvp_strip_up]. assumption. }
    match goal with |- context [mvp_rewrap 1 ?x ?r] =>
      have erw : exists na' sA' sS' A' B' s s' x', mvp_rewrap 1 x r = tLambda na' sA' sS' A' B' (tUp s s' x') /\
        mvp_strip_up x' = r /\
        A' = nested_map_names (mvp_rename kn tg) (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q A)
    end.
    { destruct b; try discriminate hnb. eexists _, _, _, _, _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
      rw hstg. reflexivity. }
    destruct erw as (na' & sA' & sS' & A' & B' & s & s' & x' & erw & hsx & eA'). rw erw.
    match goal with |- context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 (tLambda _ _ _ _ _ ?bb)] =>
      destruct (mvp_lcs_lamup a1 a2 a3 a4 a5 a6 a7 a8 na' sA' sS' A' B' bb) as (bl & elc & hbl) end.
    rw elc. intros hp.
    have hnbl : mvp_noup bl = false /\ mvp_strip_up bl = mvp_strip_up x'.
    { destruct hbl as [->|[c ->]]; rw ?mvp_noup_resrc ?mvp_strip_up_resrc; split; reflexivity. }
    destruct hnbl as [hnl hsl]. rw hsx in hsl.
    have hJ0 : #|md.(ind_bodies)| <= #|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind') by lia.
    have hl := tau_capb_lamup_only _ hueg _ _ _ _ _ _ _ _ _ _ _ _ hnl hsl hJ0 hp.
    destruct (mvp_lamupx_arg_mb_mt_inv _ _ _ _ _ _ _ _ _ hl)
      as (na0 & na0' & sA0 & b0 & c0 & j & bd & A0 & rs & bdy4 & ea & _ & _ & hu & _ & hdom & _ & _ & hnth & _ & _ & hty).
    have eb := f_equal (fun t => match t with tLambda _ _ _ _ _ t0 => t0 | _ => tRel 0 end) ea.
    have eA0 := f_equal (fun t => match t with tLambda _ _ _ A1 _ _ => A1 | _ => tRel 0 end) ea.
    cbn beta iota in eb, eA0. subst bdy4.
    destruct (mvp_upc_strip _ _ _ _ _ hu) as [ex _]. rw hsl in ex. symmetry in ex.
    injection ex as ej er. subst j. rw hbody in hnth. injection hnth as <-.
    apply app_inj_length_l in er as [_ ers]; [|rw !mvp_params_at_length; reflexivity].
    rw hBi -ers in hty. split.
    * apply forallb2_length in hty. rw /mvp_ref_idx length_map List.length_rev length_map in hty. exact hty.
    * intros pp B0' hB. rw nth_error_map in hB. destruct (nth_error (mvp_key_caps rest kn tg md k') pp) as [c'|] eqn:hcp; [|discriminate].
      injection hB as <-.
      destruct (tau_forallb2_nth_r _ _ _ pp (nested_binder_decl c') hty) as (x & hx & hf); [rw nth_error_map hcp; reflexivity|].
      destruct x as [[|r]| | | | | | | | | | | | | | | | | | | ]; try discriminate.
      { (* the lambda variable, at a domain accepted by [mvp_dom_wb]: free
           of the target, lifts allowed (run 51) *)
        right. have hwf := tau_free_of_dom _ hueg A0 sA0 hdom.
        move: hf. rw /mvp_lxcap_typeb. destruct mvp_cx; [|discriminate]. intros hA.
        rw -eA0 eA' in hwf hA.
        split; [reflexivity|]. split; [exact hx|].
        exists na, sA, sS, A, B, b. split; [reflexivity|]. split; [exact hwf|].
        exact (eqb_eq _ _ hA). }
      move: hf. rw /mvp_lxcap_typeb /mvp_ccap_typeb. move=> /andP [hr hc].
      destruct (nth_error (mvp_key_caps rest kn tg md k) (#|mvp_key_caps rest kn tg md k| - 1 - r)) as [c|] eqn:hcc; [|discriminate].
      left. exists r, c. split; [exact hx|split; [exact hcc|split; [exact (proj1 (Nat.ltb_lt _ _) hr)|]]].
      exact (eqb_eq _ _ hc).
Qed.

(** Run 9 stage 4 (D1): the statement read off an inner occurrence at any
    depth: it is the reference to its (capture-free) copy.  Proved by
    induction through key arguments and lambda bodies ([mvp_occ_ind]); the
    inner case is [tau_inner_arg], the same as for a field occurrence. *)
Definition tau_ref_stmt (cert : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true)
  (capscopies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) (t : term) : Prop :=
  forall g q' m2 E1 E2 (f : nat -> nat) ind1 u1 args1 k' Bs, t = tInd ind1 u1 args1 ->
  mvp_inner_occ_h rest kn t = true ->
  mvp_occurrence rest kn tg md g q' t = Some (ind1, k') ->
  In k' (mvp_inner_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g q' t q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)) ->
  #|Bs| = np -> pars_fit gt mt w Bs ->
  (forall i, E1 (q' + i) ≡ penv gt w mt Bs i) -> (forall i, E2 (m2 + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q' t| = #|mvp_key_caps rest kn tg md k'| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
     nth p (map E1 (List.rev (mvp_occ_captures rest q' t))) ∅ ∈ interp gt w junk B) ->
  (forall i, In i (mvp_occ_captures rest q' t) -> E2 (f i) ≡ E1 i) ->
  Box (interp g' w E1 (nested_map_names (mvp_rename kn tg) t) ≡
  interp g' w E2 (tInd (mkInd tg (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_inner_keys rest kn tg md) k' + inductive_ind ind1)))
    (mvp_instance md) (mvp_params_at (mvp_npars md) m2 ++ map (fun i => tRel (f i)) (List.rev (mvp_occ_captures rest q' t))))).

(** A key argument with an inner view, given the statement for the inner
    occurrence: the [hinner] obligation of [tau_container_field_transfer_core]. *)
Lemma tau_inner_arg (cert : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true)
  (capscopies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) g q ind0 u args ind k Bs Es a n t' :
  mvp_occurrence rest kn tg md g q (tInd ind0 u args) = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| (tInd ind0 u args) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall i, tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs
     (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))) (#|mvp_occ_captures rest q (tInd ind0 u args)| + i)
    ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q (tInd ind0 u args)| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))) ∅ ∈ interp gt w junk B) ->
  (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g q (tInd ind0 u args) q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)) ->
  In a (firstn (mvp_ind_npars rest ind0 args) args) ->
  mvp_inner_view rest kn q a = Some (n, t') ->
  (forall X, (forall i, i < q -> noccur_between i 1 X) ->
     interp g' w Es X ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))))
       (mvp_abstract (mvp_occ_captures rest q (tInd ind0 u args)) q X)) ->
  tau_ref_stmt cert capscopies t' ->
  interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
  interp g' w (tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))))
    (mvp_arg_c rest kn tg md g q (mvp_occ_captures rest q (tInd ind0 u args)) a).
Proof.
  intros hocc hin htg hl fit hγ hγc caplen csfit hcov ha einn habs IHt.
  destruct (mvp_occurrence_some _ _ _ _ _ _ _ hocc) as [hn hgq0].
  set (occ := mvp_occ_captures rest q (tInd ind0 u args)) in *.
  have hio := tau_inner_view_occ _ _ _ _ einn.
  destruct (tau_inner_occ_tInd _ hio) as (ind1 & u1 & args1 & et'). subst t'.
  have hgq' : (g <=? n + q) = true by (apply Nat.leb_le; lia).
  have hst : mvp_step rest kn g q (tInd ind0 u args) (n + q) (tInd ind1 u1 args1).
  { exists ind0, u, args, a, n. split; [reflexivity|]. split; [rw hn /=; apply Nat.leb_le; exact hgq0|].
    by split; [|split]. }
  have ho0 : exists k', mvp_occurrence rest kn tg md g (n + q) (tInd ind1 u1 args1) = Some (ind1, k').
  { rw /mvp_occurrence (mvp_inner_occ_h_iocc _ _ _ hio) hgq' /=. eexists; reflexivity. }
  destruct ho0 as [k' ho0].
  have hk'i := hcov _ _ _ _ _ _ hst (mvp_reach_refl _ _ _ _ _) ho0.
  destruct (tau_inner_copy_ref g q ind0 u args ind k a n _ _ _ hocc hin ha einn ho0 hk'i) as [icl ity].
  have hcov' : (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g (n + q) (tInd ind1 u1 args1) q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)).
  { intros q1 t1 q2 t2 ind' k'' hs hr ho. eapply (hcov _ _ _ _ ind' _ hst); [econstructor; eassumption|exact ho]. }
  have ho0k : mvp_occ_k rest kn tg md (mvp_inner_keys rest kn tg md) g (n + q) (tInd ind1 u1 args1) = Some (ind1, k')
    by rw -mvp_occurrence_k; exact ho0.
  rw /mvp_arg_c einn. cbv beta iota. rw ho0k.
  match goal with |- context [mvp_lcs ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?x] =>
    refine (SetLogic.trans _ (SetLogic.sym (tau_interp_lcs _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 x))) end.
  destruct (mvp_inner_view_inv _ _ _ _ _ _ einn) as [(-> & ea & h)|[(-> & hli & hcn & na & sA & sS & A & B & ea)|[(-> & et3 & hU)|(-> & hg & hcn & na & sA & sS & A & B & b & ea & et4)]]].
  - subst a. cbn [mvp_rewrap].
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by exact (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha)).
    have hsub : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i occ
      := fun i hi => tau_inner_caps_sub q ind0 u args ind1 u1 args1 i ha hi.
    assert (hE2 : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) ->
      tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ)) (0 + mvp_cap_index occ (i - 0)) ≡ Es i).
    { intros i hi. destruct (tau_cap_index_in occ i (hsub i hi)) as [hlt hnth]. rw Nat.sub_0_r Nat.add_0_l.
      unfold tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i) #|mvp_key_caps rest kn tg md k|); [|lia].
      rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
      rw map_nth hnth. reflexivity. }
    assert (csin : forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B).
    { intros pp B hB. destruct (ity pp B hB) as [(r & c & hr & hc & hlt & ->)|(hn1 & _)]; [|discriminate hn1].
      rw /mvp_ref_idx nth_error_map in hr.
      destruct (nth_error (List.rev (mvp_occ_captures rest (0 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
      injection hr as hr. rw Nat.sub_0_r in hr. cbn [Nat.add] in hr. subst r.
      have hii : In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
      destruct (tau_cap_index_in occ i (hsub i hii)) as [hlt0 hnth0].
      have -> : nth pp (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map; apply nth_error_Some; change (0 + q) with q in hi; congruence|].
        rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
      have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i) (map Es (List.rev occ)) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
        replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i)) with (mvp_cap_index occ i) by lia.
        rw hnth0. reflexivity. }
      rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
    destruct (IHt g q #|occ| Es _ (fun i => 0 + mvp_cap_index occ (i - 0)) ind1 u1 args1 k' Bs eq_refl hio ho0 hk'i hsa hcov' hl fit hγ hγc icl csin hE2) as [hr].
    exact hr.
  - subst a.
    have hsub : forall i', In (S i') (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i' occ
      := fun i' hi => tau_inner_caps_sub_lam q ind0 u args na sA sS A B ind1 u1 args1 i' ha hi.
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by exact (tau_src_occb_lam _ _ _ _ _ _ (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha))).
    destruct (mvp_lam_inner_occ_h_inv _ _ _ hli) as (na1 & sA1 & sS1 & A1 & B1 & t1 & e1 & _ & hcA & _).
    injection e1 as _ _ _ eA _ _. subst A1.
    destruct (tau_abstract_lam_ind occ q na sA sS A B ind1 u1 args1) as (B' & args'' & eab).
    rw /mvp_arg_old eab. cbn [nested_map_names mvp_rewrap].
    apply tau_interp_lam_ext_mem.
    + rw mvp_abstract_rename. apply habs. intros i hi. rw noccur_between_nested_map_names.
      apply closedn_noccur_between. eapply closed_upwards; [exact hcA|lia].
    + intros x hxA.
      set (CE := tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ))).
      assert (hγx : forall i, scons x Es (S q + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγ i)).
      assert (hγcx : forall i, scons x CE (S #|occ| + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγc i)).
      assert (hE2 : forall i, In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) ->
        scons x CE (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ≡ scons x Es i).
      { intros [|i'] hi; [reflexivity|].
        replace (S i' - 1) with i' by lia.
        change (scons x CE (1 + mvp_cap_index occ i') ≡ Es i').
        change (scons x CE (1 + mvp_cap_index occ i')) with (CE (mvp_cap_index occ i')).
        destruct (tau_cap_index_in occ i' (hsub i' hi)) as [hlt hnth].
        unfold CE, tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i') #|mvp_key_caps rest kn tg md k|); [|lia].
        rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
        rw map_nth hnth. reflexivity. }
      assert (csin : forall p B0, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B0 ->
        nth p (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B0).
      { have hP : forall c, c <> tg -> negb (c == tg).
        { intros c0 hc0. destruct (c0 == tg) eqn:e; [|reflexivity]. exfalso. apply hc0. exact (eqb_eq _ _ e). }
        intros pp B0 hB. destruct (ity pp B0 hB) as [(r & c & hr & hc & hlt & ->)|(_ & hr0 & na2 & sA2 & sS2 & A2 & B2 & t2 & ea & hwf & ->)].
        2:{ (* run 27 (C3): the capture [0] is the bound value [x] *)
          injection ea as _ _ _ eA _ _. subst A2.
          rw /mvp_ref_idx nth_error_map in hr0.
          destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
          injection hr0 as hr0. destruct i as [|i']; [|cbn in hr0; discriminate hr0].
          have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = x.
          { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
            rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
          have hw : wfm (fun c => negb (c == tg)) 0 _ = true := hwf.
          refine (transpS (fun X => x ∈ X) _ hxA).
          refine (trans (interp_genv g' gt w 0 _ CE _ hw (tau_target_genv_at_agree gt tg mt caps)) _).
          exact (interp_closed gt w 0 _ CE junk _ hw (fun n hn => match Nat.nlt_0_r n hn with end)). }
        rw /mvp_ref_idx nth_error_map in hr.
        destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
        injection hr as hr.
        have hii : In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
        destruct i as [|i']; [exfalso; cbn in hr; discriminate hr|].
        have hr1 : (S i' <? 1) = false by reflexivity. rw hr1 in hr. injection hr as hr.
        have er0 : mvp_cap_index occ (S i' - 1) = r := hr.
        have er : r = mvp_cap_index occ (S i' - 1) by lia. clear er0 hr.
        replace (S i' - 1) with i' in er by lia. subst r.
        destruct (tau_cap_index_in occ i' (hsub i' hii)) as [hlt0 hnth0].
        have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = Es i'.
        { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
          rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
        have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i') (map Es (List.rev occ)) ∅ = Es i'.
        { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
          replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i')) with (mvp_cap_index occ i') by lia.
          rw hnth0. reflexivity. }
        rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
      destruct (IHt g (S q) (S #|occ|) (scons x Es) (scons x CE) (fun i => if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ind1 u1 args1 k' Bs
        eq_refl hio ho0 hk'i hsa hcov' hl fit hγx hγcx icl csin hE2) as [hr].
      have emap : mvp_ref_idx 1 occ (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1)) =
        map (fun i => tRel (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1))) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1))).
      { rw /mvp_ref_idx. apply map_ext_in => i hi. by destruct (i <? 1). }
      rw emap. exact hr.
  - (* Run 39 (D1): a lifted inner occurrence [tUp^m (I_j ..)], read through its lifts *)
    refine (SetLogic.trans (tau_interp_strip_names _ _ _ _ _) (SetLogic.trans _ (SetLogic.sym (tau_interp_rewrap0 _ _ _ _ _)))).
    rw -et3.
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by (rw et3; exact (tau_src_occb_strip _ (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha)))).
    have hsub : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) -> In i occ
      := fun i hi => tau_inner_caps_sub_strip q ind0 u args a ind1 u1 args1 i ha (eq_sym et3) hi.
    assert (hE2 : forall i, In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) ->
      tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ)) (0 + mvp_cap_index occ (i - 0)) ≡ Es i).
    { intros i hi. destruct (tau_cap_index_in occ i (hsub i hi)) as [hlt hnth]. rw Nat.sub_0_r Nat.add_0_l.
      unfold tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i) #|mvp_key_caps rest kn tg md k|); [|lia].
      rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
      rw map_nth hnth. reflexivity. }
    assert (csin : forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B ->
      nth p (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B).
    { intros pp B hB. destruct (ity pp B hB) as [(r & c & hr & hc & hlt & ->)|(hn1 & _)]; [|discriminate hn1].
      rw /mvp_ref_idx nth_error_map in hr.
      destruct (nth_error (List.rev (mvp_occ_captures rest (0 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
      injection hr as hr. rw Nat.sub_0_r in hr. cbn [Nat.add] in hr. subst r.
      have hii : In i (mvp_occ_captures rest q (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
      destruct (tau_cap_index_in occ i (hsub i hii)) as [hlt0 hnth0].
      have -> : nth pp (map Es (List.rev (mvp_occ_captures rest q (tInd ind1 u1 args1)))) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map; apply nth_error_Some; change (0 + q) with q in hi; congruence|].
        rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
      have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i) (map Es (List.rev occ)) ∅ = Es i.
      { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
        replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i)) with (mvp_cap_index occ i) by lia.
        rw hnth0. reflexivity. }
      rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
    destruct (IHt g q #|occ| Es _ (fun i => 0 + mvp_cap_index occ (i - 0)) ind1 u1 args1 k' Bs eq_refl hio ho0 hk'i hsa hcov' hl fit hγ hγc icl csin hE2) as [hr].
    exact hr.
  - (* Run 49 (route G): a lambda over a lifted inner occurrence: the lambda
       case above, the body being read through its lifts as in the
       previous case *)
    subst a.
    have hsub : forall i', In (S i') (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) -> In i' occ
      := fun i' hi => tau_inner_caps_sub_lamup q ind0 u args na sA sS A B b ind1 u1 args1 i' ha (eq_sym et4) hi.
    have hsa : src_occb kn tg #|md.(ind_bodies)| (tInd ind1 u1 args1)
      by (rw et4; exact (tau_src_occb_strip _ (tau_src_occb_lam _ _ _ _ _ _ (tau_src_occb_arg _ _ _ _ htg (tau_firstn_in _ _ _ ha))))).
    destruct (mvp_lamup_occ_h_inv _ _ _ hg) as [_ (na1 & sA1 & sS1 & A1 & B1 & t1 & e1 & _ & hcA & _)].
    injection e1 as _ _ _ eA _ _. subst A1.
    have eab : exists B' b', mvp_abstract occ q (tLambda na sA sS A B b) = tLambda na sA sS (mvp_abstract occ q A) B' b'
      by (eexists _, _; reflexivity).
    destruct eab as (B' & b' & eab).
    rw /mvp_arg_old eab. cbn [nested_map_names mvp_rewrap].
    apply tau_interp_lam_ext_mem.
    + rw mvp_abstract_rename. apply habs. intros i hi. rw noccur_between_nested_map_names.
      apply closedn_noccur_between. eapply closed_upwards; [exact hcA|lia].
    + intros x hxA.
      set (CE := tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs (map Es (List.rev occ))).
      assert (hγx : forall i, scons x Es (S q + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγ i)).
      assert (hγcx : forall i, scons x CE (S #|occ| + i) ≡ penv gt w mt Bs i) by (intros i; exact (hγc i)).
      assert (hE2 : forall i, In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) ->
        scons x CE (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ≡ scons x Es i).
      { intros [|i'] hi; [reflexivity|].
        replace (S i' - 1) with i' by lia.
        change (scons x CE (1 + mvp_cap_index occ i') ≡ Es i').
        change (scons x CE (1 + mvp_cap_index occ i')) with (CE (mvp_cap_index occ i')).
        destruct (tau_cap_index_in occ i' (hsub i' hi)) as [hlt hnth].
        unfold CE, tau_cap_env. destruct (Nat.ltb_spec (mvp_cap_index occ i') #|mvp_key_caps rest kn tg md k|); [|lia].
        rw -map_rev List.rev_involutive (nth_indep _ _ (Es 0)); [rw length_map; lia|].
        rw map_nth hnth. reflexivity. }
      assert (csin : forall p B0, nth_error (map nb_type (mvp_key_caps rest kn tg md k')) p = Some B0 ->
        nth p (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ ∈ interp gt w junk B0).
      { have hP : forall c, c <> tg -> negb (c == tg).
        { intros c0 hc0. destruct (c0 == tg) eqn:e; [|reflexivity]. exfalso. apply hc0. exact (eqb_eq _ _ e). }
        intros pp B0 hB. destruct (ity pp B0 hB) as [(r & c & hr & hc & hlt & ->)|(_ & hr0 & na2 & sA2 & sS2 & A2 & B2 & t2 & ea & hwf & ->)].
        2:{ (* run 27 (C3): the capture [0] is the bound value [x] *)
          injection ea as _ _ _ eA _ _. subst A2.
          rw /mvp_ref_idx nth_error_map in hr0.
          destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
          injection hr0 as hr0. destruct i as [|i']; [|cbn in hr0; discriminate hr0].
          have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = x.
          { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
            rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
          have hw : wfm (fun c => negb (c == tg)) 0 _ = true := hwf.
          refine (transpS (fun X => x ∈ X) _ hxA).
          refine (trans (interp_genv g' gt w 0 _ CE _ hw (tau_target_genv_at_agree gt tg mt caps)) _).
          exact (interp_closed gt w 0 _ CE junk _ hw (fun n hn => match Nat.nlt_0_r n hn with end)). }
        rw /mvp_ref_idx nth_error_map in hr.
        destruct (nth_error (List.rev (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1))) pp) as [i|] eqn:hi; [|discriminate].
        injection hr as hr.
        have hii : In i (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)) by (apply in_rev; exact (nth_error_In _ _ hi)).
        destruct i as [|i']; [exfalso; cbn in hr; discriminate hr|].
        have hr1 : (S i' <? 1) = false by reflexivity. rw hr1 in hr. injection hr as hr.
        have er0 : mvp_cap_index occ (S i' - 1) = r := hr.
        have er : r = mvp_cap_index occ (S i' - 1) by lia. clear er0 hr.
        replace (S i' - 1) with i' in er by lia. subst r.
        destruct (tau_cap_index_in occ i' (hsub i' hii)) as [hlt0 hnth0].
        have -> : nth pp (map (scons x Es) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1)))) ∅ = Es i'.
        { rw (nth_indep _ _ (scons x Es 0)); [rw length_map; apply nth_error_Some; change (1 + q) with (S q) in hi; congruence|].
          rw map_nth (nth_error_nth _ _ _ hi). reflexivity. }
        have e : nth (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i') (map Es (List.rev occ)) ∅ = Es i'.
        { rw (nth_indep _ _ (Es 0)); [rw length_map List.length_rev; lia|]. rw map_nth rev_nth; [lia|].
          replace (#|occ| - S (#|mvp_key_caps rest kn tg md k| - 1 - mvp_cap_index occ i')) with (mvp_cap_index occ i') by lia.
          rw hnth0. reflexivity. }
        rw -e. apply csfit. rw nth_error_map hc. reflexivity. }
      destruct (IHt g (S q) (S #|occ|) (scons x Es) (scons x CE) (fun i => if i <? 1 then i else 1 + mvp_cap_index occ (i - 1)) ind1 u1 args1 k' Bs
        eq_refl hio ho0 hk'i hsa hcov' hl fit hγx hγcx icl csin hE2) as [hr].
      have emap : mvp_ref_idx 1 occ (mvp_occ_captures rest (1 + q) (tInd ind1 u1 args1)) =
        map (fun i => tRel (if i <? 1 then i else 1 + mvp_cap_index occ (i - 1))) (List.rev (mvp_occ_captures rest (S q) (tInd ind1 u1 args1))).
      { rw /mvp_ref_idx. apply map_ext_in => i hi. by destruct (i <? 1). }
      refine (SetLogic.trans (tau_interp_strip_names _ _ _ _ _) (SetLogic.trans _ (SetLogic.sym (tau_interp_rewrap0 _ _ _ _ _)))).
      rw -et4 emap. exact hr.
Qed.

(** An inner occurrence read at depth [q'] in [E1] is the reference to its
    copy read at depth [m2] in [E2]: both environments carry the block
    parameters above these depths. *)
Lemma tau_inner_ref_interp (cert : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true)
  (capscopies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) t : tau_ref_stmt cert capscopies t.
Proof.
  induction t as [t IHt] using mvp_occ_ind_u.
  intros g q' m2 E1 E2 f ind1 u1 args1 k' Bs et hio hoa hk'i hsa hcov hl fit hγ hγ2 caplen csfit hE2. subst t. constructor.
  have hk' : In k' (mvp_keys rest kn tg md) by (apply mvp_dedup_complete, in_or_app; left; exact hk'i).
  destruct (mvp_inner_occ_h_inv _ _ _ _ _ hio) as (cdecl' & body' & hlk' & hb' & hidx' & hlen').
  refine (trans (tau_container_field_transfer_core g q' (tInd ind1 u1 args1) ind1 k' Bs E1 hoa hk' hsa hl fit hγ _ _
    (fun cmd h => cert k' cmd hk' h) (fun cmd b j h => capscopies k' cmd b j hk' h) _) _).
  - exact caplen.
  - exact csfit.
  - intros ind2 u2 args2 a2 n2 t2 e2 ha2 einn2 habs. injection e2 as <- <- <-.
    assert (hγc : forall i, tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k'| Bs
        (map E1 (List.rev (mvp_occ_captures rest q' (tInd ind1 u1 args1)))) (#|mvp_occ_captures rest q' (tInd ind1 u1 args1)| + i)
      ≡ penv gt w mt Bs i).
    { intros i. rw caplen. unfold tau_cap_env. destruct (Nat.ltb_spec (#|mvp_key_caps rest kn tg md k'| + i) #|mvp_key_caps rest kn tg md k'|); [lia|].
      replace (#|mvp_key_caps rest kn tg md k'| + i - #|mvp_key_caps rest kn tg md k'|) with i by lia. reflexivity. }
    refine (tau_inner_arg cert capscopies g q' ind1 u1 args1 ind1 k' Bs E1 a2 n2 t2 hoa hk' hsa hl fit hγ hγc caplen csfit hcov ha2 einn2 habs _).
    destruct (mvp_inner_view_inv _ _ _ _ _ _ einn2) as [(_ & e & _)|[(_ & _ & _ & na & sA & sS & A & B & e)|[(_ & e & _)|(_ & _ & _ & na & sA & sS & A & B & b & ea & e)]]].
    + subst t2. exact (proj1 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2))).
    + exact (proj1 (proj2 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2))) _ _ _ _ _ _ e).
    + (* Run 39 (D1): a lifted inner occurrence *)
      rw e. exact (proj1 (proj2 (proj2 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2))))).
    + (* Run 49: a lambda over a lifted inner occurrence *)
      rw e. exact (proj2 (proj2 (proj2 (IHt _ _ _ eq_refl a2 (tau_firstn_in _ _ _ ha2)))) _ _ _ _ _ _ ea).
  - rw /mvp_original_field hoa. cbn [nested_field_target].
    have -> : mvp_occ_indices rest kn tg (tInd ind1 u1 args1) = []
      by rw /mvp_occ_indices /mvp_ind_npars hlk' -hlen' skipn_all.
    rw -(mvp_base_inner rest kn tg md k' hk'i).
    have lo : #|mvp_originals rest kn tg md| = #|md.(ind_bodies)| by rw /mvp_originals length_map.
    rw lo.
    set (J' := #|md.(ind_bodies)| + (mvp_base rest kn tg md k' + inductive_ind ind1)).
    have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
    have eu : ind_universes mt = Monomorphic_ctx by (rw -mono; reflexivity).
    have hnpt : ind_npars mt = np := tau_target_npars.
    have Bsl : #|Bs| = ind_npars mt by rw hnpt.
    have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
    have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
    set (ic := mvp_occ_captures rest q' (tInd ind1 u1 args1)) in *.
    pose proof (h1 := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q' E1 J' (map tRel (List.rev ic)) hγ).
    pose proof (h2 := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl m2 E2 J' (map (fun i => tRel (f i)) (List.rev ic)) hγ2).
    rw eu hnpt in h1. rw eu hnpt in h2.
    rw !app_nil_r /mvp_instance mono.
    refine (trans h1 (trans _ (sym h2))). apply fequal. rw !map_map.
    apply ST.map_eqS. intros i hi. apply in_rev in hi. cbn [interp]. exact (sym (hE2 i hi)).
Qed.

Theorem tau_container_field_transfer g q t ind k Bs Es :
  mvp_occurrence rest kn tg md g q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  src_occb kn tg #|md.(ind_bodies)| t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures rest q t| = #|mvp_key_caps rest kn tg md k| ->
  (forall p B, nth_error (map nb_type (mvp_key_caps rest kn tg md k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures rest q t))) ∅ ∈ interp gt w junk B) ->
  (forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
       #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true) ->
  (forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|) ->
  (forall q1 t1 q2 t2 ind' k', mvp_step rest kn g q t q1 t1 -> mvp_reach rest kn g q1 t1 q2 t2 ->
     mvp_occurrence rest kn tg md g q2 t2 = Some (ind', k') -> In k' (mvp_inner_keys rest kn tg md)) ->
  interp gs w Es t ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md g q t)).
Proof.
  intros hocc hin htg hl fit hγ caplen csfit cert capscopies hinn.
  refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
    (src_occb_ok _ _ _ _ htg)) _).
  refine (tau_container_field_transfer_core g q t ind k Bs Es hocc hin htg hl fit hγ caplen csfit
    (fun cmd h => cert k cmd hin h) (fun cmd b j h => capscopies k cmd b j hin h) _).
  intros ind0 u args a n t' -> ha einn habs.
  assert (hγc : forall i, tau_cap_env gt mt v [] #|mvp_key_caps rest kn tg md k| Bs
      (map Es (List.rev (mvp_occ_captures rest q (tInd ind0 u args)))) (#|mvp_occ_captures rest q (tInd ind0 u args)| + i)
    ≡ penv gt w mt Bs i).
  { intros i. rw caplen. unfold tau_cap_env. destruct (Nat.ltb_spec (#|mvp_key_caps rest kn tg md k| + i) #|mvp_key_caps rest kn tg md k|); [lia|].
    replace (#|mvp_key_caps rest kn tg md k| + i - #|mvp_key_caps rest kn tg md k|) with i by lia. reflexivity. }
  exact (tau_inner_arg cert capscopies g q ind0 u args ind k Bs Es a n t' hocc hin htg hl fit hγ hγc caplen csfit hinn ha einn habs
    (tau_inner_ref_interp cert capscopies t')).
Qed.


(** ** Constructor fields (G6b): the source constructor telescope read in
    the τ step corresponds field by field to the compiled telescope. *)

Context (certs : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
      #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true)
  (caps_copies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|)
  (deps : mvp_deps_capb rest kn tg md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
  (capsok : mvp_caps_okb rest kn tg md) (idx : mvp_indices_okb kn tg md).

(** A field into the source block itself is not an occurrence of a container
    (the generic-target form of [rec_arg_facts]). *)
Lemma tau_rec_arg_facts b c dd Δd ind' u' args' s' : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  In dd c.(cstr_args) ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn ->
  ind'.(inductive_ind) < #|md.(ind_bodies)| /\ forallb (no_ind_occ kn) args' /\
  (forall g q, mvp_occurrence rest kn tg md g q dd.(decl_type) = None) /\
  src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
Proof.
  intros hbi hci hd hdec hm.
  assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
  { move: fok => /forallb_forall /(_ b hbi) /forallb_forall /(_ c hci) /forallb_forall /(_ dd hd). exact. }
  have hso : src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
  { rw /src_occb (mvp_bounded_okb_spec kn md bnd b c dd hbi hci hd). move: h => /andP [-> _]. reflexivity. }
  move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm.
    move: hn => /andP [hn _]. by rw hm eqb_refl in hn.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rw hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt hargs]]]]].
    injection e as e1 _ e3. subst ind0 args0.
    have hlt' : inductive_ind ind' < #|md.(ind_bodies)|.
    { have hs : nth_error (mvp_arities #|md.(ind_params)| md.(ind_bodies)) (inductive_ind ind') <> None by rw hlt.
      apply nth_error_Some in hs. by rw /mvp_arities length_map in hs. }
    split; [exact hlt'|split; [exact hargs|split; [|exact hso]]].
    intros g q. rw /mvp_occurrence. destruct (mvp_iocc rest kn (decl_type dd)) eqn:hno; [|reflexivity].
    destruct (g <=? q); [|reflexivity].
    destruct (decl_type dd) eqn:et; try reflexivity.
    cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm. cbn in hno.
    move: hno => /andP [hn' _]. by rw hm eqb_refl in hn'.
Qed.

Section TCtor.
Context (b : one_inductive_body) (hb : In b md.(ind_bodies)) (c : constructor_body) (hc : In c b.(ind_ctors))
  (Bs : list ZFSet) (hl : #|Bs| = np) (fit : pars_fit gt mt w Bs).
Let Tc := List.rev c.(cstr_args).
Let fo := mvp_first_occ rest kn Tc.
Let rn := nested_map_names (mvp_rename kn tg).
Let o := #|mvp_originals rest kn tg md|.

Lemma tau_field_facts i d : nth_error Tc i = Some d ->
  decl_body d = None /\ src_occb kn tg #|md.(ind_bodies)| (decl_type d).
Proof.
  intros hi.
  move: deps => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
  split.
  - move: (proj1 (forallb_forall _ _) (mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps) d (nth_error_In _ _ hi)).
    rw /is_assumption. by case: decl_body.
  - move: fok => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) /forallb_forall hf.
    have hd : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
    move: (hf _ hd) => /andP [htg _].
    have hbd := mvp_bounded_okb_spec kn md bnd b c d hb hc hd.
    by apply/andP.
Qed.

Lemma tau_field_corr q d Es : nth_error Tc q = Some d ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb rest kn tg md fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  interp gs w Es d.(decl_type) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) o (mvp_original_field rest kn tg md fo q d.(decl_type))).
Proof.
  intros hq hEs capinv.
  destruct (tau_field_facts q d hq) as [hbody htg].
  destruct (mvp_occurrence rest kn tg md fo q (decl_type d)) as [[ind k]|] eqn:hocc.
  - have hk := mvp_keys_complete rest kn tg md b c q d ind k hb hc hq hocc.
    move: (deps) => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps.
    have hcaps := mvp_caps_okb_spec rest kn tg md b c q d ind k capsok hb hc hq hocc.
    have hccl := proj2 (proj2 (mvp_copy_capb_spec _ _ _ _ copy)).
    refine (tau_container_field_transfer fo q _ ind k Bs Es hocc hk htg hl fit hEs _ _
      certs caps_copies
      (fun q1 t1 q2 t2 ind' k' hs hr ho => mvp_inner_keys_complete0 rest kn tg md b c q d q1 t1 q2 t2 ind' k' hb hc hq hs hr
        (ltac:(rw -mvp_occurrence_k; exact ho)))).
    + rw -(mvp_binders_sim_length _ _ hcaps) mvp_cap_binders_length. reflexivity.
    + intros p B hp. rw -(proj2 hcaps) /mvp_cap_binders nth_error_map nth_error_mapi in hp.
      destruct (nth_error (List.rev (mvp_occ_captures rest q (decl_type d))) p) as [i|] eqn:hi; [|discriminate].
      have hin : In i (mvp_occ_captures rest q (decl_type d)) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
      destruct (mvp_caps_closedb_spec rest kn tg md b c q d (ind, k) hccl hb hc hq hocc i hin) as (e & he & hcl).
      destruct (mvp_depsb_capture _ _ _ _ _ _ _ hdeps q d (ind, k) hq hocc i hin) as (hlt & hfix & _).
      cbn [Nat.add] in hlt, hfix.
      destruct (hfix hlt) as (d' & hd' & hfx). fold Tc in he, hd'. rw he in hd'. injection hd' as <-.
      have eqi : q - 1 - i = q - S i by lia.
      cbn in hp. fold Tc in hp. rw eqi he in hp. cbn in hp. injection hp as <-.
      have elow : mvp_lower (q - S i) (decl_type e) = decl_type e by rw /mvp_lower PCUICClosed.subst_closedn.
      rw elow. fold rn.
      have elift : lift0 p (rn (decl_type e)) = rn (decl_type e).
      { rw /rn -nested_map_names_lift lift_closed //. }
      rw elift.
      have hpl := nth_error_Some_length hi.
      rw (nth_indep _ ∅ (Es 0)); [rw length_map; exact hpl|].
      rw (map_nth Es) (nth_error_nth _ _ _ hi).
      have hpos : q - S i < q by lia.
      pose proof (h := capinv (q - S i) e hpos he hfx hcl).
      have eqj : q - 1 - (q - S i) = i by lia.
      rw eqj in h. exact h.
  - rw /mvp_original_field hocc mvp_view_of_term_target.
    exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ htg)).
Qed.

(* G7e (E4): the types of the compiled fields do not depend on the sort
   annotations of the field list. *)
Lemma mvp_fields_types t u oo f res : forall (T T' : context) q0, map decl_type T = map decl_type T' ->
  map decl_type (nested_constructor_fields t u oo (mvp_fields f q0 T res)) =
  map decl_type (nested_constructor_fields t u oo (mvp_fields f q0 T' res)).
Proof.
  induction T as [|d T IH]; intros [|d' T'] q0 e; try discriminate; [reflexivity|].
  cbn in e. injection e as e1 e2.
  cbn [mvp_fields nested_constructor_fields map vass decl_type]. rw e1. now rw (IH T' _ e2).
Qed.

Lemma tau_sfields_corr L : forall q R Es Et res,
  (forall i d, nth_error L i = Some d -> nth_error Tc (q + i) = Some d) ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) -> (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  tau_env_rel R Es Et ->
  tau_fields_okb tg mt q R (nested_constructor_fields tg (mvp_instance md) o
    (mvp_fields (mvp_original_field rest kn tg md fo) q L res)) (map rn c.(cstr_indices)) = true ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb rest kn tg md fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q L
    (nested_constructor_fields tg (mvp_instance md) o (mvp_fields (mvp_original_field rest kn tg md fo) q L res))
    c.(cstr_indices) (map rn c.(cstr_indices)) Es Et.
Proof.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have eu : ind_universes mt = Monomorphic_ctx by (rw -mono; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rw eu.
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  induction L as [|d L IH]; intros q R Es Et res hL hEs hEt rel okb capinv.
  - cbn [mvp_fields nested_constructor_fields sfields_corr]. cbn [mvp_fields nested_constructor_fields tau_fields_okb] in okb.
    rw map_map. apply ST.map_eqS. intros t ht.
    destruct (andb_prop _ _ (proj1 (forallb_forall _ _) okb (rn t) (in_map _ _ _ ht))) as [hnoR hfree].
    have hso := mvp_indices_okb_spec kn tg md idx b c t hb hc ht.
    refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ hso)) _).
    refine (trans (tau_free_interp gt tg mt caps [] v _ _ Es hfree) _).
    exact (tau_noR_interp gt w R _ Es Et hnoR rel).
  - cbn [mvp_fields nested_constructor_fields sfields_corr decl_type vass].
    cbn [mvp_fields nested_constructor_fields tau_fields_okb decl_type vass] in okb.
    set (tt := nested_field_target tg (mvp_instance md) o (mvp_original_field rest kn tg md fo q (decl_type d))) in *.
    destruct (andb_prop _ _ okb) as [okd okr].
    have hq : nth_error Tc q = Some d. { have h := hL 0 d eq_refl. now rw Nat.add_0_r in h. }
    pose proof (e1 := tau_field_corr q d Es hq hEs capinv).
    pose proof (e2 := tau_field_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q R Es Et tt okd hEt rel).
    split; [split|].
    + unfold sfield_sem. revert e2.
      destruct (classify_ifield _ _ _ _ _ tt); intros e2; first [exact (trans e1 e2)|exact e2].
    + intros Δ ind' u' args' s' hdec hm.
      have hin : In d c.(cstr_args) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hq).
      destruct (tau_rec_arg_facts b c d Δ ind' u' args' s' hb hc hin hdec hm) as [hlt [hargs [hocc hso]]].
      have ett : tt = rn (decl_type d).
      { unfold tt. rw /mvp_original_field hocc mvp_view_of_term_target. reflexivity. }
      destruct (decompose_prods_rename (mvp_rename kn tg) _ _ _ _ _ hdec) as [Δ' [hdec' hlen]].
      fold rn in hdec'. rw -ett in hdec'.
      destruct ind' as [m' i']. cbn in hm. subst m'.
      unfold rn in hdec'. cbn [nested_map_names] in hdec'.
      rw /nested_map_inductive /mvp_rename /= eqb_refl in hdec'.
      have okd2 := okd. unfold tau_field_okb in okd2. cbv zeta in okd2. apply andb_prop in okd2 as [noR okd'].
      revert okd'.
      destruct (classify_ifield _ _ _ _ _ tt) as [j it| |] eqn:kind; intros okd'.
      * destruct (classify_irec_spec _ _ _ _ _ _ _ _ kind) as [ett' _].
        rw ett' in hdec'. cbn [PCUICInductiveRenaming.decompose_prods] in hdec'.
        assert (hΔ := f_equal (fun x => fst (fst x)) hdec'). cbn [fst] in hΔ.
        assert (hT := f_equal (fun x => snd (fst x)) hdec'). cbn [fst snd] in hT.
        injection hT as hji hu ha.
        rw -hΔ in hlen. cbn in hlen.
        split; [rw -hlen; reflexivity|]. split; [cbn; rw -hji; reflexivity|].
        assert (ea : map (interp gs w Es) args' ≡ map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) args')).
        { rw map_map. apply ST.map_eqS. intros a0 ha0.
          have hs0 : src_occb kn tg #|md.(ind_bodies)| a0.
          { have hT' := decompose_prods_noocc tg _ _ _ _ _ (proj1 (andb_prop _ _ hso)) hdec. cbn in hT'.
            move: hT' => /andP [_ /forallb_forall /(_ a0 ha0) ht].
            rw /src_occb ht /=. apply (ind_occ_ok_impl (fun i => negb (kn == i.(inductive_mind)))).
            - intros [mi ii] hi. rw /kn_bounded /=. cbn in hi.
              destruct (eqb_spec mi kn) as [->|]; [by rw eqb_refl in hi|reflexivity].
            - apply no_ind_occ_ok. move: hargs => /forallb_forall. now apply. }
          exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
            (src_occb_ok _ _ _ _ hs0)). }
        unfold mvp_rename in ea. rw -ha map_app in ea.
        assert (eB : map (interp g' w Es) (container_args (ind_npars mt) q) ≡ Bs).
        { have h := @iblock_args_interp cf gt tg mt xpredT sht [] v Es Bs q Bsl hEs.
          unfold container_args in h |- *. rw map_map in h. rw map_map. exact h. }
        assert (eit : map (interp g' w Es) it ≡ map (interp gt w Et) it).
        { refine (trans (tau_free_interp_map gt tg mt caps [] v _ it Es okd') _).
          apply ST.map_eqS. intros a0 ha0. apply (tau_noR_interp gt w R a0 Es Et); [|exact rel].
          unfold tau_noR in noR |- *. apply forallb_forall. intros r hr.
          have h := proj1 (forallb_forall _ _) noR r hr. rw ett' in h. cbn in h.
          rw forallb_app in h. apply andb_prop in h as [_ h].
          exact (proj1 (forallb_forall _ _) h a0 ha0). }
        refine (trans ea _).
        exact (trans (fequal (fun l => l ++ map (interp g' w Es) it) eB) (fequal (fun l => Bs ++ l) eit)).
      * discriminate okd'.
      * unfold tau_free in okd'.
        have h := decompose_prods_wfm_head _ _ _ _ _ _ _ _ _ okd' hdec'.
        cbn in h. rw eqb_refl in h. discriminate h.
    + intros a a' link.
      apply (IH (S q) (tau_bump (tau_field_recb tg mt q tt) R) (scons a' Es) (scons a Et) res).
      * intros i d' hi. have h := hL (S i) d' hi. now rw -plus_n_Sm in h.
      * intros i. exact (hEs i).
      * intros i. exact (hEt i).
      * apply tau_env_rel_scons; [exact rel|]. intros hrec. unfold tau_field_recb in hrec.
        unfold sfield_link in link. revert hrec link.
        destruct (classify_ifield _ _ _ _ _ tt); intros hrec link; try discriminate. exact (fstS link).
      * exact okr.
      * intros p e hp hpe hfix hcl. destruct (Nat.eq_dec p q) as [->|ne'].
        -- rw hq in hpe. injection hpe as <-.
           have e0 : S q - 1 - q = 0 by lia. rw e0. cbn [scons].
           destruct (andb_prop _ _ hfix) as [hnokn hnone].
           destruct (mvp_occurrence rest kn tg md fo q (decl_type d)) as [ik|] eqn:hocc; [discriminate|].
           have ett : tt = rn (decl_type d) by rw /tt /mvp_original_field hocc mvp_view_of_term_target.
           destruct (tau_field_facts q d hq) as [_ htg]. destruct (andb_prop _ _ htg) as [hnotg _].
           have hno := no_ind_occ_mvp_rename_target kn tg _ hnokn hnotg.
           unfold sfield_link in link. rw ett in link.
           rw (no_ind_occ_fixed tg xpredT _ _ q _ hno) in link.
           pose proof (h := transpS (fun X => X ∈ _) (sym (fstS link)) (sndS link)).
           refine (transpS (fun X => a' ∈ X) _ h).
           apply (interp_noccur gt w _ xpredT); [|intros i hi; discriminate].
           intros k _. rw noccur_between_nested_map_names. apply closedn_noccur_between.
           apply (closed_upwards (k := 0)); [exact hcl|lia].
        -- have hp' : p < q by lia.
           have e0 : S q - 1 - p = S (q - 1 - p) by lia. rw e0. cbn [scons].
           exact (capinv p e hp' hpe hfix hcl).
Qed.

End TCtor.


(** ** Parameters and the inductive semantics (G6b) *)

Context (hpa : forallb is_assumption md.(ind_params)) (hnp : md.(ind_npars) = np).

Lemma tau_ptel_target : ptel mt = ptel md.
Proof. rw /ptel /mt. cbn [mvp_compile nested_declaration_block ind_params]. now rw (mvp_params_context md hpa). Qed.

Lemma tau_penv_transfer pv j : penv gs w md pv j ≡ penv gt w mt pv j.
Proof.
  unfold penv. rw tau_ptel_target. apply ST.tenv_assumptions; [| |reflexivity]; rw /ptel forallb_rev; exact hpa.
Qed.

Section TBody.
Context (i : nat) (b : one_inductive_body) (hb : nth_error md.(ind_bodies) i = Some b)
  (Bs : list ZFSet) (hl : #|Bs| = np) (fit : pars_fit gt mt w Bs).
Let b' := nested_declaration_body tg (mvp_instance md) #|mvp_originals rest kn tg md| (mvp_params md) i
  (mvp_original_body rest kn tg md b).

Lemma tau_body_target : nth_error mt.(ind_bodies) i = Some b'.
Proof. exact (mvp_compile_original_body rest kn tg md i b hb). Qed.

Lemma tau_sctors_corr : sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) b'.(ind_ctors).
Proof.
  have hbin : In b md.(ind_bodies) := nth_error_In _ _ hb.
  have hb'in : In b' mt.(ind_bodies) := nth_error_In _ _ tau_body_target.
  destruct (andb_prop _ _ blk) as [_ hblk].
  have hctors := proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) hblk b' hb'in).
  revert hctors.
  cbn [b' nested_declaration_body ind_ctors mvp_original_body nbv_constructors nbv_sort].
  rw map_map.
  set (F := fun x : constructor_body => nested_declaration_constructor tg (mvp_instance md)
    #|mvp_originals rest kn tg md| (mvp_params md) i (ind_sort b) (mvp_original_constructor rest kn tg md x)).
  intros hctors.
  assert (gen : forall Cs, (forall x, In x Cs -> In x b.(ind_ctors)) ->
    sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn Cs (map F Cs)); [|exact (gen _ (fun x h => h))].
  induction Cs as [|c Cs IH]; intros hsub; cbn [map sctors_corr]; [constructor|].
  split; [|apply IH; intros x hx; apply hsub; now right].
  have hc : In c b.(ind_ctors) by (apply hsub; now left).
  have okb := hctors (F c) (in_map F _ _ hc).
  set (c' := F c) in *.
  have eargs : List.rev c'.(cstr_args) = nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args)))) 0
      (mvp_orig_sorts rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
  { by rw /c' /= List.rev_involutive. }
  (* G7e (E4): only the sort annotations of the occurrence fields differ
     from the source field list; the semantic checks read the types. *)
  have etys := mvp_fields_types tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))))
    (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices)) _ _ 0
    (mvp_orig_sorts_types rest kn tg md (mvp_first_occ rest kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args))). specialize (etys hxf hxf hxf hxf hxf).
  have eidx : c'.(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices).
  { rw /c' /= ST.nested_fields_result skipn_app skipn_all2; [by rw mvp_params_at_length /mvp_params List.length_rev length_map|].
    by rw mvp_params_at_length /mvp_params List.length_rev length_map Nat.sub_diag skipn_0. }
  rw eargs eidx in okb |- *.
  erewrite tau_fields_okb_types in okb; [|exact etys].
  eapply sfields_corr_types; [exact (eq_sym etys)|].
  apply (tau_sfields_corr b hbin c hc Bs hl fit (List.rev c.(cstr_args)) 0 [] _ _ _).
  - intros j d hj. exact hj.
  - intros j. exact (tau_penv_transfer Bs j).
  - intros j. reflexivity.
  - apply tau_env_rel_nil. intros j. exact (tau_penv_transfer Bs j).
  - exact okb.
  - intros p e hp. exfalso. lia.
Qed.

Theorem tau_ind_sem_transfer Is : Sort.is_propositional b.(ind_sort) = false -> caps i = 0 ->
  tau_img gt tg mt xpredT caps [] v Bs i Is ≡ ind_sem gs md b [] v (Bs ++ Is).
Proof.
  intros hsort ci.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  have dt : declared_minductive Σt tg mt by (rw /declared_minductive /lookup_env /=; now left).
  have eu : ind_universes mt = Monomorphic_ctx by (rw -mono; reflexivity).
  have instt : consistent_instance_ext (Σt, φ) mt.(ind_universes) [] by (rw eu; reflexivity).
  have hnpt : ind_npars mt = np := tau_target_npars.
  have Bsl : #|Bs| = ind_npars mt by rw hnpt.
  have Asl : #|Bs| = ind_npars md by rw hnp.
  refine (tau_source_realization Σt gt modeled wfr eq_refl tg mt xpredT sht dt φ v valid [] instt caps nopi Bs Bsl fit
    gs md [] Bs Asl i b b' tau_body_target eq_refl ci hsort _ kn Is tau_sctors_corr).
  intros k c hk.
  have hbin : In b md.(ind_bodies) := nth_error_In _ _ hb.
  have hc : In c b.(ind_ctors) := nth_error_In _ _ hk.
  move: deps => /forallb_forall /(_ _ hbin) /forallb_forall /(_ _ hc) hdeps.
  have hass := mvp_depsb_assumptions _ _ _ _ _ _ _ hdeps.
  split; [exact (proj1 (forallb_assumption_spec _) hass)|].
  apply ST.context_assumptions_forallb. rw -forallb_rev. exact hass.
Qed.

End TBody.

End TContainer.

End TauSource.
End ModelNestedTauSource.
