(* Distributed under the terms of the MIT license. *)
(** * The universe instance congruence

    Two instantiations of one typed term at EQUAL universe instances are
    convertible:

      cmp_universe_instance (eq_universe Σ ) u u' ->
      Σ ;;; Γ |- t : A ->
      Σ ;;; Γ@[u] ⊢ t@[u] =s t@[u'] : A@[u]

    This is the statement the tree used to take from the rule [conv_Alpha]
    wherever it relates one term at two instances.  The rule's other uses
    related two copies of ONE node differing only in the annotations they
    store, and those are their nodes' own congruences, not instances of this.
    It is proved here INDEPENDENTLY, by induction on the typing derivation with
    one congruence of [convSpec0] per typing rule, which is what let the rule
    be deleted; see [TO_REVIEW.md].

    The induction is the one [Typing/PCUICUnivSubstitutionTyp.v] makes, with the
    same motive on conversions, namely [unit]: the recursion only ever goes
    through [typing], and [type_Conv]'s nested conversion derivation is moved
    by [convSpec0_subst_instance] rather than by an induction hypothesis.

    Each case is its node's congruence, so the derivation this file BUILDS
    rests on nothing but those congruences.  One case transports a conversion
    the input derivation already contained, [type_Conv]'s; what the theorem
    says is that the congruence adds no rule of its own, which is what deleting
    [conv_Alpha] needed.

    Three things recur.  A congruence states the RIGHT node's premises at the
    right node's own annotations, and those are the substituted premises at
    [u'], which [typing_subst_instance] supplies; the two annotations are
    compared by [eq_sort_SubstUnivPreserving] on a sort and by [subst_equal_inst_inst]
    on an instance; and a congruence that concludes at the left node's type is
    already at the type the motive asks for, since a typing rule and its
    congruence record the same one.

    Two cases state the right node's premises in the LEFT context: a fixed
    point, whose congruence types both blocks in one context, and a match,
    whose congruence carries the right node retyped at the left node's result
    type.  Both go through [ctx_conv_ui], the relation between [Γ@[u]] and
    [Γ@[u']], which the induction's own hypothesis for [wf_local] supplies:
    a declaration records the sort of its type, and a typed context relation
    COMPARES that sort, so the two instantiations relate directly. *)

From Stdlib Require Import ssreflect ssrbool CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardSpecification
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICContextConversionTyp PCUICRenameTyp PCUICSubslet PCUICSubstitution
  PCUICSubstCongr PCUICWeakeningTyp PCUICFixObligationSubst.
From MetaRocq.PCUIC Require Import PCUICStringShape.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section UnivInstanceCongr.

Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf_ext_wk Σ}.

Local Definition wfΣ1 : wf Σ := wf_ext_wk_wf _ wfΣ.
Local Existing Instance wfΣ1.

(** ** The two motives *)

Definition uic_pred (Γ : context) (t A : term) : Type :=
  forall u u' univs,
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    consistent_instance_ext (Σ.1, univs) Σ.2 u' ->
    cmp_universe_instance
      (eq_universe (global_ext_constraints (Σ.1, univs)) ) u u' ->
    @convSpec0 cf gc typing (Σ.1, univs) Γ@[u]  t@[u] t@[u'] A@[u].

Definition uic_conv_pred (Γ : context)  (t v A : term) : Type
  := unit.

Abbreviation uic_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × uic_pred Γ' t T)%type) (only parsing).

(** ** Reading the premises

    A judgement in the induction carries the typing and the congruence side by
    side.  Most cases want the typing at the two instances, which is
    [typing_subst_instance], and only the subterm that the congruence compares
    wants the induction hypothesis.  The [lt_conj_*] lemmas of
    [PCUICCumulSize] read either side off a premise. *)

(** ** Transport to one instance

    The judgement transport, [lt_su] of [PCUICUnivSubstitutionTyp.v] with the
    induction hypothesis replaced by [typing_subst_instance]: here the
    hypothesis proves a conversion and not a typing. *)
Lemma lt_ui {Γ j u univs} :
  lift_typing1 (typing Σ) Γ j ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  lift_typing0 (typing (Σ.1, univs) Γ@[u])
    (Judge (option_map (subst_instance u) j.(j_term))
           j.(j_typ)@[u]
           (option_map (subst_instance_sort u) j.(j_univ))
           j.(j_rel)).
Proof using All.
  intros X cu. destruct j as [tm ty univ rel]; cbn.
  eapply lift_typing_mapu
    with (f := subst_instance u) (fu := subst_instance_sort u).
  - eapply lift_typing_impl; [exact X|].
    intros t T HT. exact (typing_subst_instance (wfΣ := wfΣ) cu HT).
  - reflexivity.
  - intros r s. exact (relevance_subst_opt u r s).
Qed.

Lemma wfl_ui {Ξ u univs} :
  All_local_env (lift_typing1 uic_conj) Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  wf_local (Σ.1, univs) Ξ@[u].
Proof using All.
  intros X cu.
  exact (wf_local_subst_instance (Σ := Σ) (wfΣ := wfΣ) (Γ := Ξ) (u := u) (univs := univs) cu (wfl_conj_fst X)).
Qed.

(** ** Comparing the two annotations

    A sort and an instance the node records are DUPLICATED data that every
    congruence compares, and equal instances make the two copies comparable. *)
Lemma sort_ui {s u u' univs} :
  cmp_universe_instance
    (eq_universe (global_ext_constraints (Σ.1, univs)) ) u u' ->
  eq_sort (global_ext_constraints (Σ.1, univs))  s@[u] s@[u'].
Proof using cf Σ.
  intro h. now eapply (eq_sort_SubstUnivPreserving _ ).
Qed.

(** A sort that types something is well formed after substitution; the
    congruences ask for the RIGHT node's sorts to be. *)
Lemma wfsort_ui {Γ ty s u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  Σ ⨾ Γ ⊢ ty : tSort s -> wf_sort (Σ.1, univs) s@[u].
Proof using All.
  intros cu h. eapply (wf_sort_subst_instance Σ); [exact wfΣ1| |exact cu].
  eapply typing_wf_sort; [exact wfΣ1|exact h].
Qed.

(** ** The walk of a saturated node

    A [tInd], a [tConstruct] and a [tProj] carry their arguments, and the
    congruence compares the two lists along the DECLARED telescope at the left
    instance; that is the walk the typing rule makes, with the induction
    hypothesis at each argument. *)
Lemma ctx_inst_uic {Γ args Ξ u u' univs} :
  ctx_inst (Prop_local_conj (typing Σ) uic_pred) Γ args Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u' ->
  cmp_universe_instance
    (eq_universe (global_ext_constraints (Σ.1, univs)) ) u u' ->
  conv_ctx_inst
    (fun Δ t v A => @convSpec0 cf gc typing (Σ.1, univs) Δ  t v A) Γ@[u]
    (List.map (subst_instance u) args) (List.map (subst_instance u') args)
    Ξ@[u].
Proof using All.
  intros X cu cu' hcmp.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih].
  - constructor.
  - rw subst_instance_context_cons /=. constructor.
    + exact (Hty.2 _ _ _ cu cu' hcmp).
    + rw -(subst_instance_subst_telescope u [i] 0 Ξ'). exact ih.
  - rw subst_instance_context_cons /=. constructor.
    rw -(subst_instance_subst_telescope u [b] 0 Ξ'). exact ih.
Qed.

(** Forgetting the induction hypothesis in the two records, which the case
    needs in order to rebuild the node's own typing: the endpoint premise of
    [conv_Case] is that typing substituted at [u'] and retyped. *)
Lemma ctx_inst_fst {Γ args Ξ} :
  ctx_inst (Prop_local_conj (typing Σ) uic_pred) Γ args Ξ ->
  ctx_inst (typing Σ) Γ args Ξ.
Proof using Type.
  intro X.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih];
    constructor; [exact Hty.1|exact ih|exact ih].
Qed.

Lemma csc_fst {Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 uic_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => uic_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun Σ' Γ' => wf_local Σ' Γ') typing Σ Γ ci p ps
    mdecl idecl indices predctx.
Proof using Type.
  intros [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof
          no_projs indices_eq sort_eq].
  econstructor; tea.
  - exact (wfl_conj_fst wfpctx).
  - exact (ctx_inst_fst ind_inst).
Qed.

Lemma cbt_fst {Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 uic_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => uic_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl ptm brs ->
  case_branch_typing (fun Σ' Γ' => wf_local Σ' Γ') typing Σ Γ ci p ps
    mdecl idecl ptm brs.
Proof using Type.
  intros [wfbrs Hbrs]. econstructor; [exact wfbrs|].
  eapply All2i_impl; [exact Hbrs|].
  intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
  split; [exact eqbctx|].
  split; [exact (wfl_conj_fst wfbrctx)|].
  split; [exact hbod.1|exact hbty.1].
Qed.

(** The same walk with the induction hypothesis dropped, which is what the
    side conditions of a match ask for: they are not comparisons. *)
Lemma ctx_inst_ui1 {Γ args Ξ u univs} :
  ctx_inst (Prop_local_conj (typing Σ) uic_pred) Γ args Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  ctx_inst (typing (Σ.1, univs)) Γ@[u]
    (List.map (subst_instance u) args) Ξ@[u].
Proof using All.
  intros X cu.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih].
  - constructor.
  - rw subst_instance_context_cons /=. constructor.
    + exact (typing_subst_instance (wfΣ := wfΣ) cu Hty.1).
    + rw -(subst_instance_subst_telescope u [i] 0 Ξ'). exact ih.
  - rw subst_instance_context_cons /=. constructor.
    rw -(subst_instance_subst_telescope u [b] 0 Ξ'). exact ih.
Qed.

(** ** The two [tCase] side-condition records

    [csc_su] and [cbt_su] of [PCUICUnivSubstitutionTyp.v], with the induction
    hypothesis replaced by [typing_subst_instance]: none of the premises these
    records carry is a comparison. *)
Lemma csc_ui {Γ ci p ps mdecl idecl indices u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 uic_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => uic_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_side_conditions (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs)
    Γ@[u] ci p@[u] (subst_instance_sort u ps) mdecl idecl
    (List.map (subst_instance u) indices)
    (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]).
Proof using All.
  intros isdecl Hside cu.
  destruct Hside as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst
                     iscof no_projs indices_eq sort_eq].
  econstructor; tea.
  - now eapply subst_instance_wf_predicate.
  - destruct Σ as [Σ0 φ]; cbn in *.
    eapply (consistent_ext_trans Σ0 φ univs); tea.
  - rw -subst_instance_case_predicate_context -subst_instance_app_ctx.
    exact (wfl_ui wfpctx cu).
  - now eapply is_allowed_ind_elimination_subst_instance.
  - now apply relevance_subst.
  - pose proof (c := ctx_inst_ui1 ind_inst cu).
    assert (etel : subst_instance u
                     (List.rev (subst_instance p.(puinst)
                        (ind_params mdecl ,,, ind_indices idecl : context)))
                 = List.rev (subst_instance (subst_instance u p.(puinst))
                        (ind_params mdecl ,,, ind_indices idecl : context))).
    { rw -rev_subst_instance. now rw subst_instance_two_context. }
    rw map_app etel in c.
    exact c.
  - by rw /= indices_eq.
  - by rw /= sort_eq.
Qed.

Lemma cbt_ui {Γ ci p ps mdecl idecl brs u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 uic_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => uic_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
    brs ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_branch_typing (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs)
    Γ@[u] ci p@[u] (subst_instance_sort u ps) mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]) p@[u])
    (List.map (map_branch (subst_instance u) id) brs).
Proof using All.
  intros isdecl wfp Hbrty cu.
  destruct Hbrty as [wfbrs Hbrs].
  econstructor.
  - now eapply subst_instance_wf_branches.
  - rw -{1}(map_id idecl.(ind_ctors)).
    eapply All2i_map, (All2i_impl Hbrs).
    cbn -[case_branch_type case_branch_context case_predicate_context
          it_mkLambda_or_LetIn].
    intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
    split; [exact eqbctx|].
    rw -subst_instance_case_predicate_context.
    rw (subst_instance_case_branch_type (Σ := Σ) u ci mdecl idecl p
               (case_predicate_context ci.(ci_ind) mdecl idecl p) br i cdecl).
    cbn [map_pair fst snd].
    rw -subst_instance_app_ctx.
    split; [exact (wfl_ui wfbrctx cu)|].
    split.
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hbod.1).
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hbty.1).
Qed.

(** A predicate and a branch cache the declared context's binder names, and a
    universe substitution leaves that cache alone, so the two sides of the
    congruence agree on it outright. *)
Lemma eq_ctx_names_refl (Δ : context) : eq_context_upto_names Δ Δ.
Proof using Type.
  induction Δ as [|d Δ ih]; constructor; [|exact ih].
  destruct d as [na [b|] T sd]; constructor; reflexivity.
Qed.

(** The branches of a match.  [conv_branches] compares the two bodies in the
    LEFT branch's context at the LEFT branch's type, and both are the
    instantiated branch type, which the branch's own cache identifies with the
    declared one up to names. *)
Lemma conv_brs_ui {Γ ci p ps mdecl idecl brs ctors n u u' univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u' ->
  cmp_universe_instance
    (eq_universe (global_ext_constraints (Σ.1, univs)) ) u u' ->
  All2i (fun i cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) mdecl cdecl) ×
    (let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br
       (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
       i cdecl in
     All_local_env (lift_typing1 uic_conj) (Γ ,,, brctxty.1)
     × uic_conj (Γ ,,, brctxty.1) br.(bbody) brctxty.2
     × uic_conj (Γ ,,, brctxty.1) brctxty.2 (tSort ps))) n ctors brs ->
  ∑ typs, conv_branches
    (fun Δ t v A => @convSpec0 cf gc typing (Σ.1, univs) Δ  t v A)
    Γ@[u] p@[u]
    (List.map (map_branch (subst_instance u) id) brs)
    (List.map (map_branch (subst_instance u') id) brs) typs.
Proof using All.
  intros cu cu' hcmp H.
  induction H as [|i cdecl br ctors0 brs0 hhead htail ih].
  - exists []. constructor.
  - destruct ih as [typs ctail].
    destruct hhead as (eqbctx & wfbrctx & hbod & hbty).
    (* the branch's cache identifies the declared branch context with the
       instantiated one, and a universe substitution commutes with that
       instantiation *)
    assert (e1 : (case_branch_type ci.(ci_ind) mdecl idecl p br
                    (case_motive
                       (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
                    i cdecl).1 = inst_case_branch_context p br).
    { rw -(case_branch_context_eq (ci := ci.(ci_ind)) (mdecl := mdecl)
             (cdecl := cdecl) (p := p) (br := br) eqbctx). reflexivity. }
    pose proof (h := hbod.2 _ _ _ cu cu' hcmp).
    rw subst_instance_app_ctx e1 inst_case_branch_context_subst_instance in h.
    exists (((case_branch_type ci.(ci_ind) mdecl idecl p br
               (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
               i cdecl).2)@[u] :: typs).
    constructor; [|exact ctail].
    split; [apply eq_ctx_names_refl|exact h].
Qed.

(** [] into any problem, by two appeals to symmetry. *)
(** ** The ambient context at the two instances

    [conv_Fix] and [conv_CoFix] type BOTH blocks in ONE context, so the
    definitions substituted at [u'] have to be read in [Γ@[u]].
    [typing_subst_instance] gives them in [Γ@[u']], and the two contexts are
    related by the congruence itself: the induction's hypothesis for
    [wf_local] carries one for each declaration.  A declaration records the
    sort of its type, and a typed context relation COMPARES that sort, so the
    two instantiations relate directly. *)
Lemma ctx_conv_ui {Γ u u' univs}
  (cu : consistent_instance_ext (Σ.1, univs) Σ.2 u)
  (cu' : consistent_instance_ext (Σ.1, univs) Σ.2 u')
  (hcmp : cmp_universe_instance
            (eq_universe (global_ext_constraints (Σ.1, univs)) )
            u u') :
  All_local_env (lift_typing1 uic_conj) Γ ->
  (wf_local (Σ.1, univs) Γ@[u]
   × conv_ctx (Σ.1, univs) Γ@[u] Γ@[u'])%type.
Proof using All.
  intro X0.
  induction X0 using All_local_env_ind1; [split; constructor|].
  destruct IHX0 as [w ih].
  set (Σ' := (Σ.1, univs)) in *.
  rw !subst_instance_cons. split.
  { apply All_local_env_snoc; [exact w|]. exact (lt_ui (lt_conj_fst X) cu). }
  constructor; [exact ih|].
  destruct decl as [na [b|] ty sd]; cbn in X |- *; rename X into hj.
  - (* a let-bound declaration *)
    destruct hj as [hb (s & hty & [[es rel]])]. cbn in hb, hty, es. subst s.
    assert (cty : @convSpec0 cf gc typing Σ' Γ@[u]  ty@[u] ty@[u']
                    (tSort sd@[u]))
      by exact (hty.2 _ _ _ cu cu' hcmp).
    assert (htyu' : Σ' ;;; Γ@[u] |- ty@[u'] : tSort sd@[u]).
    { eapply type_Conv with (A := tSort sd@[u']) (s := Sort.super sd@[u]).
      - eapply context_conversion_typing; [exact ih|exact w|].
        exact (typing_subst_instance (wfΣ := wfΣ) cu' hty.1).
      - apply type_Sort; [exact w|]. exact (wfsort_ui cu hty.1).
      - apply conv_Sort; [exact w| | |].
        + exact (wfsort_ui cu' hty.1).
        + exact (wfsort_ui cu hty.1).
        + cbn. symmetry. now apply sort_ui. }
    eapply all_decls_alpha_vdef; [reflexivity|exact (sort_ui hcmp)| |].
    + split; [exact (hb.2 _ _ _ cu cu' hcmp)|].
      eapply type_Conv with (A := ty@[u']) (s := sd@[u]).
      * eapply context_conversion_typing; [exact ih|exact w|].
        exact (typing_subst_instance (wfΣ := wfΣ) cu' hb.1).
      * exact (typing_subst_instance (wfΣ := wfΣ) cu hty.1).
      * eapply conv_Sym. exact cty.
    + split; [now apply id|exact htyu'].
  - (* an assumption *)
    destruct hj as [_ (s & hty & [[es rel]])]. cbn in hty, es. subst s.
    eapply all_decls_alpha_vass; [reflexivity|exact (sort_ui hcmp)|].
    split.
    + apply (id ). exact (hty.2 _ _ _ cu cu' hcmp).
    + eapply type_Conv with (A := tSort sd@[u']) (s := Sort.super sd@[u]).
      * eapply context_conversion_typing; [exact ih|exact w|].
        exact (typing_subst_instance (wfΣ := wfΣ) cu' hty.1).
      * apply type_Sort; [exact w|]. exact (wfsort_ui cu hty.1).
      * apply conv_Sort; [exact w| | |].
        { exact (wfsort_ui cu' hty.1). }
        { exact (wfsort_ui cu hty.1). }
        cbn. symmetry. now apply sort_ui.
Qed.

(** ** The two blocks of a fixed point

    The decidable checks travel with the instance
    ([wf_fixpoint_ui], [wf_cofixpoint_ui] of [PCUICUnivSubstitutionTyp]), and
    the definitions substituted at [u'] are carried into [Γ@[u]] by the
    context relation above. *)
Section FixPremises.
Context {Γ : context} {mfix : mfixpoint} {u u' : Instance.t}
        {univs : universes_decl}
        (cu : consistent_instance_ext (Σ.1, univs) Σ.2 u)
        (cu' : consistent_instance_ext (Σ.1, univs) Σ.2 u')
        (hcmp : cmp_universe_instance
                  (eq_universe (global_ext_constraints (Σ.1, univs))
                     ) u u')
        (wfΓ : All_local_env (lift_typing1 uic_conj) Γ).

Lemma on_def_type_ui :
  All (on_def_type (lift_typing1 uic_conj) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing (Σ.1, univs))) Γ@[u]) mfix@[u'].
Proof using All.
  intro H. destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
  apply All_map. eapply All_impl; [exact H|].
  intros d Hd. unfold on_def_type in *.
  pose proof (h := lt_ui (j := TypUnivRel d.(dtype) d.(dsort)
                               d.(dname).(binder_relevance))
                     (lt_conj_fst Hd) cu').
  cbn [j_term j_typ j_univ j_rel option_map] in h.
  eapply lift_typing_impl; [exact h|].
  intros t T ht. exact (context_conversion_typing hctx w ht).
Qed.

Lemma on_def_body_ui :
  All_local_env (lift_typing1 uic_conj) (Γ ,,, fix_context mfix) ->
  All (on_def_body (lift_typing1 uic_conj) (fix_context mfix) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing (Σ.1, univs)))
         (fix_context mfix@[u']) Γ@[u]) mfix@[u'].
Proof using All.
  intros wfx H. destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
  assert (wfl' : wf_local (Σ.1, univs) (Γ@[u'] ,,, fix_context mfix@[u'])).
  { pose proof (h := wfl_ui wfx cu').
    now rw subst_instance_app_ctx fix_context_subst_instance in h. }
  destruct (context_conversion_wf_local (Ξ := fix_context mfix@[u'])
              hctx w wfl') as [wx hx].
  apply All_map. eapply All_impl; [exact H|].
  intros d Hd. unfold on_def_body in *.
  pose proof (h := lt_ui (lt_conj_fst Hd) cu').
  cbn [j_term j_typ j_univ j_rel option_map] in h.
  rw subst_instance_app_ctx fix_context_subst_instance in h.
  rw subst_instance_lift fix_context_length in h.
  rw fix_context_length length_map.
  eapply lift_typing_impl; [exact h|].
  intros t T ht. exact (context_conversion_typing hx wx ht).
Qed.

Lemma mfix_uic :
  All (on_def_type (lift_typing1 uic_conj) Γ) mfix ->
  All (on_def_body (lift_typing1 uic_conj) (fix_context mfix) Γ) mfix ->
  conv_mfixpoint
    (fun Δ t v A => @convSpec0 cf gc typing (Σ.1, univs) Δ  t v A)
    (eq_sort (global_ext_constraints (Σ.1, univs)) ) Γ@[u]
    mfix@[u] mfix@[u'].
Proof using All.
  intros hty hbod.
  unfold conv_mfixpoint. apply All2_map.
  eapply All_All2; [exact (All_prod _ _ _ _ hty hbod)|].
  intros d [Hdt Hdb]. unfold on_def_type, on_def_body in Hdt, Hdb.
  cbn. repeat split.
  - exact (lt_conj_sort_pred (s := d.(dsort)) Hdt _ _ _ cu cu' hcmp).
  - pose proof (hb := lt_conj_term_pred Hdb _ _ _ cu cu' hcmp).
    cbn in hb.
    rw subst_instance_app_ctx fix_context_subst_instance in hb.
    rw subst_instance_lift fix_context_length in hb.
    rw fix_context_length length_map. exact hb.
  - exact (sort_ui hcmp).
Qed.

End FixPremises.

(** [Sort.super] is monotone, which is what moves the type index of
    [conv_Sort]: the rule concludes at the RIGHT sort's successor. *)
Lemma cmp_sort_super {s s' φ} :
  eq_sort φ  s s' -> eq_sort φ  (Sort.super s) (Sort.super s').
Proof using Type.
  intro h. apply leq_sort_antisym; apply leq_sort_super, eq_leq_sort;
    [exact h|now symmetry].
Qed.

(** ** The induction *)

(** The fixpoint and cofixpoint cases of [uic_all] differ only in the rule,
    the guard lemma and the [wf_*fixpoint_ui] lemma, which are the arguments
    of this script. *)
Ltac uic_fix rule guard_ui wf_ui :=
  intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix
    u u' univs cu cu' hcmp;
  destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx];
  cbn;
  change ((dtype decl)@[u])
    with (dtype (map_def_su (subst_instance_sort u) (subst_instance u)
                   (subst_instance u) decl));
  eapply rule;
  [ rw nth_error_map hdecl //
  | exact w
  | eapply guard_ui; tea
  | eapply guard_context_conversion; [exact (conv_ctx_undec hctx)|];
    eapply guard_ui; tea
  | apply All_map; eapply All_impl; [exact hmfixt|];
    intros d Hd; unfold on_def_type in *;
    exact (lt_ui (j := TypUnivRel d.(dtype) d.(dsort)
                        d.(dname).(binder_relevance)) (lt_conj_fst Hd) cu)
  | apply All_map; eapply All_impl; [exact hmfixb|];
    intros d Hd; unfold on_def_body in *;
    pose proof (h := lt_ui (lt_conj_fst Hd) cu);
    cbn [j_term j_typ j_univ j_rel option_map] in h;
    rw subst_instance_app_ctx fix_context_subst_instance in h;
    rw subst_instance_lift fix_context_length in h;
    rw fix_context_length length_map; exact h
  | exact (on_def_type_ui cu cu' hcmp wfΓ hmfixt)
  | exact (on_def_body_ui cu cu' hcmp wfΓ wffixctx hmfixb)
  | exact (wf_ui _ _ _ wffix)
  | exact (wf_ui _ _ _ wffix)
  | exact (mfix_uic cu cu' hcmp wfΓ hmfixt hmfixb) ].

Lemma uic_all :
  (forall Γ t A, Σ ⨾ Γ ⊢ t : A -> uic_pred Γ t A)
  × (forall Γ  t v A,
       @convSpec0 cf gc typing Σ Γ  t v A -> uic_conv_pred Γ  t v A).
Proof using All.
  apply (typing_convSpec0_ind Σ uic_pred uic_conv_pred).

  (* The thirty cases on CONVERSIONS come first, and all at once: the motive
     there is [unit].  No case on typing is discharged by mistake, since
     [uic_pred] is a conversion and never [unit]. *)
  all: try (intros; exact tt).

  (* T1. type_Rel: both sides are the same [tRel n]; [conv_Refl]. *)
  - intros Γ n decl wfΓ isdecl u u' univs cu cu' hcmp.
    cbn. apply conv_Refl.
    eapply (typing_subst_instance (wfΣ := wfΣ) (Γ := Γ) (t := tRel n) cu).
    now eapply type_Rel; [exact (wfl_conj_fst wfΓ)|].

  (* T2. type_Sort.  [conv_Sort] concludes at [tSort (Sort.super s@[u'])],
     while the goal is at [tSort (Sort.super s@[u])]; the two are equal sorts,
     so [conv_Conv] over a second [conv_Sort] moves the type index. *)
  - intros Γ s wfΓ ws u u' univs cu cu' hcmp.
    cbn. rw subst_instance_univ_super.
    pose proof (wfl := wfl_ui wfΓ cu).
    assert (wsu : wf_sort (Σ.1, univs) s@[u])
      by (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1).
    assert (wsu' : wf_sort (Σ.1, univs) s@[u'])
      by (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1).
    eapply conv_Conv with (A := tSort (Sort.super s@[u']))
                            (s := Sort.super (Sort.super s@[u])).
    + apply conv_Sort; tas. now apply sort_ui.
    + apply type_Sort; [exact wfl|now apply wf_sort_super].
    + apply conv_Sort;
        [exact wfl|now apply wf_sort_super|now apply wf_sort_super|].
      apply cmp_sort_super. symmetry. now apply sort_ui.

  (* T3. type_Prod.  [conv_Prod] at the left node's two sorts; the conclusion
     type matches by [product_subst_instance]. *)
  - intros Γ na A B s1 s2 X hB ihB u u' univs cu cu' hcmp.
    cbn. rw product_subst_instance.
    eapply conv_Prod.
    + reflexivity.
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' (lt_conj_sort_typing X)).
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' hB).
    + exact (lt_ui (j := j_vass_s na A s1) (lt_conj_fst X) cu).
    + exact (lt_conj_sort_pred (s := s1) X _ _ _ cu cu' hcmp).
    + specialize (ihB _ _ _ cu cu' hcmp).
      now rw subst_instance_cons in ihB.

  (* T4. type_Lambda.  The node records the codomain and its sort, so the rule
     sorts the codomain and the congruence reads that sort off the node. *)
  - intros Γ na A t B s1 s2 X hB ihB ht iht u u' univs cu cu' hcmp.
    cbn. eapply conv_Lambda.
    + reflexivity.
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' (lt_conj_sort_typing X)).
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' hB).
    + exact (lt_ui (j := j_vass_s na A s1) (lt_conj_fst X) cu).
    + exact (lt_conj_sort_pred (s := s1) X _ _ _ cu cu' hcmp).
    + specialize (ihB _ _ _ cu cu' hcmp).
      now rw subst_instance_cons in ihB.
    + specialize (iht _ _ _ cu cu' hcmp).
      now rw subst_instance_cons in iht.

  (* T5. type_LetIn, whose conclusion is the ZETA REDUCT of the let's type. *)
  - intros Γ na b B t A s sA X hA ihA ht iht u u' univs cu cu' hcmp.
    cbn. rw subst_instance_subst. cbn. eapply conv_LetIn.
    + reflexivity.
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' (lt_conj_sort_typing X)).
    + exact (lt_ui (j := Judge (Some b) B (Some s)
                          (Some na.(binder_relevance))) (lt_conj_fst X) cu).
    + exact (lt_conj_term_pred X _ _ _ cu cu' hcmp).
    + exact (lt_conj_sort_pred (s := s) X _ _ _ cu cu' hcmp).
    + specialize (ihA _ _ _ cu cu' hcmp).
      now rw subst_instance_cons in ihA.
    + specialize (iht _ _ _ cu cu' hcmp).
      now rw subst_instance_cons in iht.

  (* T6. type_App, which carries the binder's judgement and the codomain's
     sorting in place of the product's. *)
  - intros Γ t na A B sA sB v X hB ihB ht iht hv ihv u u' univs cu cu' hcmp.
    cbn. rw subst_instance_subst. cbn. eapply conv_App.
    + reflexivity.
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' (lt_conj_sort_typing X)).
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' hB).
    + exact (lt_ui (j := j_vass_s na A sA) (lt_conj_fst X) cu).
    + exact (lt_conj_sort_pred (s := sA) X _ _ _ cu cu' hcmp).
    + specialize (ihB _ _ _ cu cu' hcmp).
      now rw subst_instance_cons in ihB.
    + exact (iht _ _ _ cu cu' hcmp).
    + exact (ihv _ _ _ cu cu' hcmp).

  (* T7. type_Const.  This is [conv_Const] itself, at the two composed
     instances; [subst_instance_two] identifies the conclusion types. *)
  - intros Γ cst ui decl wfΓ isdecl hcons u u' univs cu cu' hcmp.
    cbn. rw subst_instance_two.
    eapply conv_Const.
    + exact (wfl_ui wfΓ cu).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + now eapply subst_equal_inst_inst; [tc|].

  (* T8. type_Ind.  The node is SATURATED, so its congruence walks the two
     argument lists along the declared telescope and concludes at the
     inductive's own sort, which is the type the rule gives. *)
  - intros Γ ind ui args mdecl idecl wfΓ isdecl hcons ind_inst
      u u' univs cu cu' hcmp.
    cbn. rw subst_instance_univ_two.
    assert (hc : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes)
                   ui@[u]).
    { destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea. }
    assert (hc' : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes)
                    ui@[u']).
    { destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea. }
    eapply (conv_Ind _ _ _  ind ui@[u] ui@[u']); tea.
    + exact (wfl_ui wfΓ cu).
    + now eapply subst_equal_inst_inst; [tc|].
    + pose proof (c := ctx_inst_uic ind_inst cu cu' hcmp).
      rw -rev_subst_instance subst_instance_ind_telescope in c. exact c.

  (* T9. type_Construct, whose type is the declared conclusion under the
     substitution its arguments make. *)
  - intros Γ ind i ui args mdecl idecl cdecl wfΓ isdecl hcons ind_inst
      u u' univs cu cu' hcmp.
    rw subst_instance_cstr_node_type [(tConstruct ind i ui args)@[u]]/=
       [(tConstruct ind i ui args)@[u']]/=.
    assert (hc : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes)
                   ui@[u]).
    { destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea. }
    assert (hc' : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes)
                    ui@[u']).
    { destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea. }
    eapply (conv_Construct _ _ _  ind i ui@[u] ui@[u']); tea.
    + exact (wfl_ui wfΓ cu).
    + now eapply subst_equal_inst_inst; [tc|].
    + pose proof (c := ctx_inst_uic ind_inst cu cu' hcmp).
      rw -rev_subst_instance subst_instance_cstr_telescope in c. exact c.

  (* T10. type_Case.  [conv_Case] states the right node's premises in the
     LEFT context, which [ctx_conv_ui] carries them into, and carries the right
     node RETYPED at the left node's result type: that retyping is the
     induction hypothesis for the rule's own sorting of [case_type], read
     backwards. *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret
      Hc IHc Hside Hbrty Hres IHres u u' univs cu cu' hcmp.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her
                        ind_inst iscof no_projs indices_eq sort_eq].
    subst indices.
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    pose proof (wfΓ := (All_local_env_app_inv wfpctx).1).
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    assert (epctx : forall v, predctx@[v]
              = case_predicate_context ci.(ci_ind) mdecl idecl p@[v])
      by (intro v;
          exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl
                   p v)).
    (* the node's own typing, which the endpoint premise is built from *)
    assert (htc : Σ ;;; Γ |- tCase ci p c brs
                  : case_type predctx p p.(pindices) c).
    { eapply type_Case;
        [exact isdecl|exact Hpret|exact Hc|exact (case_side_conditions_c_of (csc_fst Hside))
        |exact (case_branch_typing_c_of (cbt_fst Hbrty))|exact Hres]. }
    assert (hcase' : (Σ.1, univs) ;;; Γ@[u] |- tCase ci p@[u'] c@[u']
                       (List.map (map_branch (subst_instance u') id) brs)
                     : (case_type predctx p p.(pindices) c)@[u]).
    { pose proof (h := typing_subst_instance (wfΣ := wfΣ) cu' htc). cbn in h.
      eapply type_Conv
        with (A := (case_type predctx p p.(pindices) c)@[u']) (s := ps@[u]).
      - exact (context_conversion_typing hctx w h).
      - exact (typing_subst_instance (wfΣ := wfΣ) cu Hres).
      - eapply conv_Sym. exact (IHres _ _ _ cu cu' hcmp). }
    (* the right return type, read in the left context *)
    assert (hret' : (Σ.1, univs) ;;; Γ@[u] ,,, predctx@[u'] |- (preturn p)@[u']
                    : tSort ps@[u']).
    { pose proof (h := typing_subst_instance (wfΣ := wfΣ) cu' Hpret).
      rw subst_instance_app_ctx in h.
      destruct (context_conversion_wf_local (Ξ := predctx@[u']) hctx w
                  (typing_wf_local h)) as [wx hx].
      exact (context_conversion_typing hx wx h). }
    (* the predicate comparison *)
    assert (cpred : conv_predicate
              (fun Δ t v A => @convSpec0 cf gc typing (Σ.1, univs) Δ  t v A)
              (eq_universe (global_ext_constraints (Σ.1, univs)) )
              Γ@[u] p@[u] p@[u']
              (List.rev (ind_telescope mdecl idecl (p@[u]).(puinst))) ps@[u]).
    { refine (_, (_, (_, _))).
      - pose proof (cw := ctx_inst_uic ind_inst cu cu' hcmp).
        assert (etel : subst_instance u
                         (List.rev (ind_telescope mdecl idecl p.(puinst)))
                       = List.rev (ind_telescope mdecl idecl
                           (subst_instance u p.(puinst)))).
        { unfold ind_telescope. rw -rev_subst_instance.
          now rw subst_instance_two_context. }
        rw !map_app etel in cw. exact cw.
      - constructor. now eapply subst_equal_inst_inst; [tc|].
      - apply eq_ctx_names_refl.
      - pose proof (h := IHpret _ _ _ cu cu' hcmp).
        rw subst_instance_app_ctx in h.
        assert (e2 : predctx = PCUICCases.inst_case_predicate_context p)
          by exact (case_predicate_context_eq conv_pctx).
        rw e2 inst_case_predicate_context_subst_instance in h. exact h. }
    (* the branches *)
    destruct (conv_brs_ui (Γ := Γ) (ci := ci) (p := p) (ps := ps)
                (mdecl := mdecl) (idecl := idecl) (u := u) (u' := u')
                cu cu' hcmp (let 'case_branch_info _ h := Hbrty in h))
      as [typs cbrs].
    rw subst_instance_case_type (epctx u)
       [(tCase ci p c brs)@[u]]/= [(tCase ci p c brs)@[u']]/=.
    eapply conv_Case.
    + exact isdecl.
    + exact (sort_ui (s := ps) hcmp).
    + pose proof (h := typing_subst_instance (wfΣ := wfΣ) cu Hpret).
      rw subst_instance_app_ctx (epctx u) in h. exact h.
    + exact (csc_ui isdecl Hside cu).
    + exact (cbt_ui isdecl wfp Hbrty cu).
    + pose proof (h := typing_subst_instance (wfΣ := wfΣ) cu Hres).
      rw subst_instance_case_type (epctx u) in h. exact h.
    + rw -(epctx u'). exact hret'.
    + exact (csc_conv_ctx (csc_ui isdecl Hside cu') hctx w).
    + exact (cbt_conv_ctx (cbt_ui isdecl wfp Hbrty cu') hctx w).
    + exact cpred.
    + specialize (IHc _ _ _ cu cu' hcmp). cbn in IHc.
      rw !map_app in IHc. exact IHc.
    + exact cbrs.
    + rw -(epctx u) -subst_instance_case_type. exact hcase'.

  (* T11. type_Proj.  The conclusion type moves by the same rewrites as the
     rule's sort premise, which is that type. *)
  - intros Γ pr c ui mdecl idecl cdecl pdecl args sp isdecl hcons hc ihc e
      pars_inst hs ihs hcompat u u' univs cu cu' hcmp.
    pose proof (hsu := typing_subst_instance (wfΣ := wfΣ) cu hs).
    cbn in hsu. rw subst_instance_subst in hsu. cbn in hsu.
    rw subst_instance_rev subst_instance_two in hsu.
    cbn. rw subst_instance_subst. cbn. rw subst_instance_rev.
    rw subst_instance_two.
    assert (hci : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes)
                    ui@[u]).
    { destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea. }
    assert (hci' : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes)
                     ui@[u']).
    { destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea. }
    eapply conv_Proj.
    + exact isdecl.
    + exact (sort_ui hcmp).
    + exact (wfsort_ui cu' hs).
    + now eapply subst_equal_inst_inst; [tc|].
    + exact hci.
    + exact hci'.
    + rw length_map. assumption.
    + exact hsu.
    + pose proof (cpars := ctx_inst_uic pars_inst cu cu' hcmp).
      rw -rev_subst_instance subst_instance_two_context in cpars. exact cpars.
    + specialize (ihc _ _ _ cu cu' hcmp). cbn in ihc. exact ihc.
    + rw -subst_instance_univ_two.
      eapply eq_sort_subst_instance; [|exact hcompat].
      exact (consistent_instance_valid_constraints Σ.1 Σ.2 u univs wfΣ cu).

  (* T12. type_Fix.  [conv_Fix] types both blocks in [Γ@[u]]: the right-hand
     premises come from [on_def_type_ui] and [on_def_body_ui], and the guard
     for the right-hand block from [guard_context_conversion] over the same
     context relation.  Neither the guard nor [wf_fixpoint] travels along
     conversion, which is why the rule asks for them twice. *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix hobs
      u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    cbn.
    change ((dtype decl)@[u])
      with (dtype (map_def_su (subst_instance_sort u) (subst_instance u)
                     (subst_instance u) decl)).
    eapply conv_Fix.
    + rw nth_error_map hdecl //.
    + exact w.
    + eapply fix_guard_subst_instance; tea.
    + eapply guard_context_conversion; [exact (conv_ctx_undec hctx)|].
      eapply fix_guard_subst_instance; tea.
    + apply All_map. eapply All_impl; [exact hmfixt|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_ui (j := TypUnivRel d.(dtype) d.(dsort)
                          d.(dname).(binder_relevance)) (lt_conj_fst Hd) cu).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros d Hd. unfold on_def_body in *.
      pose proof (h := lt_ui (lt_conj_fst Hd) cu).
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rw subst_instance_app_ctx fix_context_subst_instance in h.
      rw subst_instance_lift fix_context_length in h.
      rw fix_context_length length_map. exact h.
    + exact (on_def_type_ui cu cu' hcmp wfΓ hmfixt).
    + exact (on_def_body_ui cu cu' hcmp wfΓ wffixctx hmfixb).
    + exact (wf_fixpoint_ui wffix).
    + exact (wf_fixpoint_ui wffix).
    + exact (mfix_uic cu cu' hcmp wfΓ hmfixt hmfixb).
    + eapply (fix_obligations_All_si Σ Γ mfix u univs guard hobs); [|obligations_typed].
      intros ob [[ht _] [hs _]]. cbv beta delta [on_obligation]. rw ob_lambda_si ob_pi_si ob_pi_sort_si.
      exact (typing_subst_instance (wfΣ := wfΣ) cu ht, typing_subst_instance (wfΣ := wfΣ) cu hs).
    + eapply (fix_obligations_All_si Σ Γ mfix u' univs guard hobs); [|obligations_typed].
      intros ob [[ht _] [hs _]]. cbv beta delta [on_obligation]. rw ob_lambda_si ob_pi_si ob_pi_sort_si.
      exact (context_conversion_typing hctx w (typing_subst_instance (wfΣ := wfΣ) cu' ht),
             context_conversion_typing hctx w (typing_subst_instance (wfΣ := wfΣ) cu' hs)).

  (* T13. type_CoFix, the same. *)
  - uic_fix conv_CoFix cofix_guard_subst_instance @wf_cofixpoint_ui.

  (* T13b. type_Prim.  [conv_Prim] at the two instances: the hypotheses at
     each instance are the premises instantiated, the right ones moved to the
     left context; the pointwise congruence is the induction hypotheses and
     the array universe follows the instance comparison. *)
  - intros Γ p prim_ty cdecl wfΓ hprim hdecl hinv hp u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    assert (hyps : forall v, consistent_instance_ext (Σ.1, univs) Σ.2 v ->
      primitive_typing_hyps typing (Σ.1, univs) Γ@[v]
        (mapu_prim (subst_instance_universe v) (subst_instance v) p)).
    { intros v cv. destruct hp as [i|f|s|a wfl [hty _] [hdef _] hvals].
      1-3: constructor.
      constructor.
      + eapply (wf_universe_subst_instance Σ); [exact wfΣ1|exact wfl|exact cv].
      + exact (typing_subst_instance (wfΣ := wfΣ) cv hty).
      + exact (typing_subst_instance (wfΣ := wfΣ) cv hdef).
      + cbn. apply All_map. eapply All_impl; [exact hvals|].
        intros x [hx _]. exact (typing_subst_instance (wfΣ := wfΣ) cv hx). }
    assert (hyps' : primitive_typing_hyps typing (Σ.1, univs) Γ@[u]
        (mapu_prim (subst_instance_universe u') (subst_instance u') p)).
    { destruct (hyps u' cu') as [i|f|s|a wfl hty hdef hvals].
      1-3: constructor.
      constructor.
      + exact wfl.
      + exact (context_conversion_typing hctx w hty).
      + exact (context_conversion_typing hctx w hdef).
      + eapply All_impl; [exact hvals|].
        intros x hx. exact (context_conversion_typing hctx w hx). }
    cbn. rw subst_instance_prim_type. eapply conv_Prim.
    + exact w.
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + exact (hyps u cu).
    + exact hyps'.
    + destruct hp as [i|f|s|a wfl [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      * exact (sort_ui (s := sType a.(array_universe)) hcmp).
      * exact (ihty _ _ _ cu cu' hcmp).
      * exact (ihdef _ _ _ cu cu' hcmp).
      * cbn. apply All2_map. clear -hvals cu cu' hcmp.
        induction hvals as [|x xs [_ ih] _ IH]; constructor.
        { exact (ih _ _ _ cu cu' hcmp). }
        exact IH.

  (* T14. type_Conv.  The nested conversion derivation is moved by
     [convSpec0_subst_instance], not by an induction hypothesis: the motive on
     conversions is [unit]. *)
  - intros Γ t A B s ht iht hB ihB cum icum u u' univs cu cu' hcmp.
    eapply conv_Conv with (A := A@[u]) (s := s@[u]).
    + exact (iht _ _ _ cu cu' hcmp).
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hB).
    + exact (convSpec0_subst_instance (wfΣ := wfΣ) cu cum).

  (* T15-T17. the lift rules: [conv_Up] at the two instances, and the raise
     and lower congruences on the left node's sorts. *)
  - intros Γ A s s' hA ihA hws hle u u' univs cu cu' hcmp.
    cbn. eapply conv_Up.
    + exact (wfsort_ui cu hA).
    + eapply (wf_sort_subst_instance Σ); [exact wfΣ1|exact hws|exact cu].
    + exact (wfsort_ui cu' hA).
    + eapply (wf_sort_subst_instance Σ); [exact wfΣ1|exact hws|exact cu'].
    + exact (sort_ui hcmp).
    + exact (sort_ui hcmp).
    + refine (leq_sort_subst_instance  _ _ u _ _ _ hle); now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + refine (leq_sort_subst_instance  _ _ u' _ _ _ hle); now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + exact (ihA _ _ _ cu cu' hcmp).
  - intros Γ t A s s' ht iht hA ihA hws hle u u' univs cu cu' hcmp.
    cbn. eapply conv_Raise.
    + exact (iht _ _ _ cu cu' hcmp).
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hA).
    + eapply (wf_sort_subst_instance Σ); [exact wfΣ1|exact hws|exact cu].
    + refine (leq_sort_subst_instance  _ _ u _ _ _ hle); now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
  - intros Γ t A s s' ht iht hA ihA hws hle u u' univs cu cu' hcmp.
    eapply conv_Lower.
    + exact (iht _ _ _ cu cu' hcmp).
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hA).
    + eapply (wf_sort_subst_instance Σ); [exact wfΣ1|exact hws|exact cu].
    + refine (leq_sort_subst_instance  _ _ u _ _ _ hle); now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* T18. type_UpA: the congruence, with the right node moved to the left
     instance's context and type by the hypothesis on the raised arity. *)
  - intros Γ na sA sB A B s s' sT sU g wfΓ hg ihg hT ihT hc hrel hws hle hU ihU u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    have d := type_UpA Σ Γ na sA sB A B s s' sT sU g hg hT hc hrel hws hle hU.
    pose proof (dL := typing_subst_instance (wfΣ := wfΣ) cu d).
    pose proof (dR := context_conversion_typing hctx w (typing_subst_instance (wfΣ := wfΣ) cu' d)).
    pose proof (hUL := typing_subst_instance (wfΣ := wfΣ) cu hU).
    have dR' : (Σ.1, univs) ;;; Γ@[u] |- (tUpA (tProd na sA sB A B) s' g)@[u']
                 : (arity_up (tProd na sA sB A B) s')@[u].
    { eapply type_Conv; [exact dR|exact hUL|].
      eapply conv_Sym. exact (ihU _ _ _ cu cu' hcmp). }
    have ihT' := ihT _ _ _ cu cu' hcmp. have ihg' := ihg _ _ _ cu cu' hcmp.
    rw subst_instance_arity_up in dL. rw subst_instance_arity_up in dR'.
    rw subst_instance_arity_up.
    cbn [subst_instance subst_instance_constr] in dL, dR', ihT', ihg' |- *.
    eapply conv_UpA; [exact dL|exact dR'|exact ihT'|exact (sort_ui hcmp)|exact ihg'].
  (* T18. type_Nat: both instances leave the same closed literal. *)
  - intros Γ key value md view wfΓ found u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    cbn. eapply conv_Refl.
    eapply type_Nat with (view := view);[exact w|exact found].
  (* T19. type_Str: through the expansions, which the hypothesis compares. *)
  - intros Γ n p e wfΓ he ihe hg hea u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    have d := type_Str Σ Γ n p e he hg hea.
    pose proof (dL := typing_subst_instance (wfΣ := wfΣ) cu d).
    pose proof (eL := typing_subst_instance (wfΣ := wfΣ) cu he).
    pose proof (dR := context_conversion_typing hctx w (typing_subst_instance (wfΣ := wfΣ) cu' d)).
    pose proof (eR := context_conversion_typing hctx w (typing_subst_instance (wfΣ := wfΣ) cu' he)).
    have ihe' := ihe _ _ _ cu cu' hcmp.
    rw !string_type_instance in dL eL dR eR ihe' |- *.
    cbn [subst_instance subst_instance_constr] in dL, dR |- *.
    have hcl := wf_local_closed_context (Σ := (Σ.1, univs)) (wfΣ := wfΣ1) (typing_wf_local eL).
    eapply conv_Trans; [exact hcl|eapply conv_str_view; [exact dL|exact eL]|].
    eapply conv_Trans; [exact hcl|exact ihe'|].
    eapply conv_Sym. eapply conv_str_view; [exact dR|exact eR].

Qed.

(** ** The congruence

    The statement the tree's consumers want: two instantiations of one typed
    term at equal instances are convertible, at the LEFT instantiation of its
    type. *)
Theorem typing_univ_instance_congr {Γ t A u u' univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u' ->
  cmp_universe_instance
    (eq_universe (global_ext_constraints (Σ.1, univs)) ) u u' ->
  Σ ⨾ Γ ⊢ t : A ->
  @convSpec0 cf gc typing (Σ.1, univs) Γ@[u]  t@[u] t@[u'] A@[u].
Proof using All.
  intros cu cu' hcmp h. exact (fst uic_all _ _ _ h _ _ _ cu cu' hcmp).
Qed.

End UnivInstanceCongr.

(** ** At a declaration's universes

    The form the consumers meet: the term is stored in a declaration, so it is
    typed at that declaration's OWN universe context, and [wf_ext_wk] for that
    context comes from the global environment rather than being assumed. *)
Lemma typing_univ_instance_congr_decl {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  (Σ : global_env_ext) Γ t A c decl u u' :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Γ ⊢ t : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u' ->
  cmp_universe_instance (eq_universe Σ ) u u' ->
  @convSpec0 cf gc typing Σ Γ@[u]  t@[u] t@[u'] A@[u].
Proof.
  destruct Σ as [Σ0 φ]. intros wfΣ look h cu cu' hcmp.
  unshelve eapply (typing_univ_instance_congr
                     (Σ := (Σ0, universes_decl_of_decl decl)) (univs := φ)
                     cu cu' hcmp h).
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

(** ** The form the consumers take it in

    A declaration's term reaches a judgement under a SUBSTITUTION: a
    projection's field type under the scrutinee and the parameters, a
    telescope's declaration under the arguments consumed so far.  The
    congruence is stated in the declared context, so getting there is the
    ambient context's weakening followed by that substitution, and both are
    available because the term is typed at the declaration's universes: it is
    closed over the declared context. *)
Section SubstInstanceConv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma wf_local_decl_instance {Δ c decl u} :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Δ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  wf_local Σ Δ@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look hw cu.
  exact (wf_local_subst_instance_decl Σ Δ c decl u wfΣ look hw cu).
Qed.

Theorem subst_instance_conv_decl {Γ Δ ss X A c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ X : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  subslet Σ Γ ss Δ@[u] ->
  @convSpec0 cf gc typing Σ Γ
    (subst0 ss X@[u]) (subst0 ss X@[v]) (subst0 ss A@[u]).
Proof using wfΣ gc gcc positivity_stable.
  intros look hX cu cv hcmp wfΓ hsub.
  pose proof (hc := typing_univ_instance_congr_decl Σ Δ X A c decl u v
                      wfΣ look hX cu cv hcmp).
  pose proof (hwΔ := wf_local_decl_instance look (typing_wf_local hX) cu).
  assert (hclX : closedn #|Δ@[u]| X@[u]).
  { rw closedn_subst_instance. len. exact (subject_closed hX). }
  assert (hclX' : closedn #|Δ@[u]| X@[v]).
  { rw closedn_subst_instance. len. exact (subject_closed hX). }
  assert (hclA : closedn #|Δ@[u]| A@[u]).
  { rw closedn_subst_instance. len. exact (type_closed hX). }
  pose proof (hw := convSpec0_weaken_ctx wfΓ hwΔ hclX hclX' hclA hc).
  exact (substitution_convSpec0_0 hsub (wf_local_weaken wfΓ hwΔ) hw).
Qed.

(** ** Reading a declaration's own judgement in the ambient context *)

Lemma conv_boundary_decl_typing {Γ Δ t T c decl u} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ t : T ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  wf_local Σ Γ ->
  Σ ⨾ Γ ,,, Δ@[u] ⊢ t@[u] : T@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look ht cu wfΓ.
  exact (weaken_ctx (Γ := Δ@[u]) Γ wfΓ
           (typing_subst_instance_decl Σ Δ t T c decl u wfΣ look ht cu)).
Qed.

Lemma wfsort_decl {Δ ty sd c decl u} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ ty : tSort sd ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  wf_sort Σ sd@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look ht cu.
  exact (typing_wf_sort wfΣ
           (typing_subst_instance_decl Σ Δ ty (tSort sd) c decl u wfΣ look ht cu)).
Qed.

Lemma sort_decl {sd u v} :
  cmp_universe_instance (eq_universe Σ ) u v ->
  eq_sort Σ  sd@[u] sd@[v].
Proof using cf Σ. intro h. now eapply (eq_sort_SubstUnivPreserving _ ). Qed.

Lemma lt_ui_decl {Γ Δ j c decl u} :
  lookup_env Σ.1 c = Some decl ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  wf_local Σ Γ ->
  lift_typing1 (typing (Σ.1, universes_decl_of_decl decl)) Δ j ->
  lift_typing0 (typing Σ (Γ ,,, Δ@[u]))
    (Judge (option_map (subst_instance u) j.(j_term))
           j.(j_typ)@[u]
           (option_map (subst_instance_sort u) j.(j_univ))
           j.(j_rel)).
Proof using wfΣ gc gcc positivity_stable.
  intros look cu wfΓ X. destruct j as [tm ty univ rel]; cbn.
  eapply lift_typing_mapu
    with (f := subst_instance u) (fu := subst_instance_sort u).
  - eapply lift_typing_impl; [exact X|].
    intros t T ht. exact (conv_boundary_decl_typing look ht cu wfΓ).
  - reflexivity.
  - intros r s. exact (relevance_subst_opt u r s).
Qed.

(** The congruence read in the DECLARED context, weakened by the ambient one.
    This is what a context relation between two instantiations needs at each
    declaration, and what the walk along a telescope needs before it
    substitutes. *)
Lemma instance_conv_decl_ctx {Γ Δ X A c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ X : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  @convSpec0 cf gc typing Σ (Γ ,,, Δ@[u])  X@[u] X@[v] A@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look hX cu cv hcmp wfΓ.
  pose proof (hc := typing_univ_instance_congr_decl Σ Δ X A c decl u v
                      wfΣ look hX cu cv hcmp).
  pose proof (hwΔ := wf_local_decl_instance look (typing_wf_local hX) cu).
  assert (hclX : closedn #|Δ@[u]| X@[u]).
  { rw closedn_subst_instance. len. exact (subject_closed hX). }
  assert (hclX' : closedn #|Δ@[u]| X@[v]).
  { rw closedn_subst_instance. len. exact (subject_closed hX). }
  assert (hclA : closedn #|Δ@[u]| A@[u]).
  { rw closedn_subst_instance. len. exact (type_closed hX). }
  exact (convSpec0_weaken_ctx wfΓ hwΔ hclX hclX' hclA hc).
Qed.

(** ** The two instantiations of a declared context

    A declaration records the sort of its type, and a typed context relation
    COMPARES that sort, so the two instantiations relate directly: no
    re-annotation is needed, which is the detour a relation keeping the sort
    fixed has to make.  Only one direction is proved; the other is this one at
    the two instances SWAPPED, since the hypothesis on them is symmetric. *)
Lemma ctx_instances_cc {Γ Δ c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Δ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  (wf_local Σ (Γ ,,, Δ@[u])
   × conv_ctx Σ (Γ ,,, Δ@[u]) (Γ ,,, Δ@[v]))%type.
Proof using wfΣ gc gcc positivity_stable.
  intros look hw cu cv hcmp wfΓ.
  induction hw using All_local_env_ind1;
    [split; [exact wfΓ|exact (conv_ctx_refl wfΓ)]|].
  destruct IHhw as [w ih].
  rw !subst_instance_cons. split.
  { apply All_local_env_snoc; [exact w|].
    exact (lt_ui_decl look cu wfΓ X). }
  constructor; [exact ih|].
  destruct decl0 as [na [b|] ty sd]; cbn in X |- *; rename X into hj.
  - (* a let-bound declaration *)
    destruct hj as [hb (s0 & hty & [[es rel]])]. cbn in hb, hty, es. subst s0.
    pose proof (cty := instance_conv_decl_ctx look hty cu cv hcmp wfΓ).
    cbn in cty.
    assert (htyv : Σ ;;; Γ ,,, Γ0@[u] |- ty@[v] : tSort sd@[u]).
    { eapply type_Conv with (A := tSort sd@[v]) (s := Sort.super sd@[u]).
      - eapply context_conversion_typing; [exact ih|exact w|].
        exact (conv_boundary_decl_typing look hty cv wfΓ).
      - apply type_Sort; [exact w|]. exact (wfsort_decl look hty cu).
      - apply conv_Sort; [exact w| | |].
        + exact (wfsort_decl look hty cv).
        + exact (wfsort_decl look hty cu).
        + cbn. symmetry. exact (sort_decl hcmp). }
    eapply all_decls_alpha_vdef; [reflexivity|exact (sort_decl hcmp)| |].
    + split; [exact (instance_conv_decl_ctx look hb cu cv hcmp wfΓ)|].
      eapply type_Conv with (A := ty@[v]) (s := sd@[u]).
      * eapply context_conversion_typing; [exact ih|exact w|].
        exact (conv_boundary_decl_typing look hb cv wfΓ).
      * exact (conv_boundary_decl_typing look hty cu wfΓ).
      * eapply conv_Sym. exact cty.
    + split; [now apply id|exact htyv].
  - (* an assumption *)
    destruct hj as [_ (s0 & hty & [[es rel]])]. cbn in hty, es. subst s0.
    eapply all_decls_alpha_vass; [reflexivity|exact (sort_decl hcmp)|].
    split.
    + apply (id ).
      pose proof (h := instance_conv_decl_ctx look hty cu cv hcmp wfΓ).
      cbn in h. exact h.
    + eapply type_Conv with (A := tSort sd@[v]) (s := Sort.super sd@[u]).
      * eapply context_conversion_typing; [exact ih|exact w|].
        exact (conv_boundary_decl_typing look hty cv wfΓ).
      * apply type_Sort; [exact w|]. exact (wfsort_decl look hty cu).
      * apply conv_Sort; [exact w| | |].
        { exact (wfsort_decl look hty cv). }
        { exact (wfsort_decl look hty cu). }
        cbn. symmetry. exact (sort_decl hcmp).
Qed.

(** The right instantiation of a declaration, read in the LEFT context.  A
    congruence states its premises there, and so does the walk along a
    telescope before it substitutes. *)
Lemma decl_type_at_left {Γ Δ ty sd c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ ty : tSort sd ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  Σ ⨾ Γ ,,, Δ@[u] ⊢ ty@[v] : tSort sd@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look hty cu cv hcmp wfΓ.
  destruct (ctx_instances_cc look (typing_wf_local hty) cu cv hcmp wfΓ)
    as [w ih].
  eapply type_Conv with (A := tSort sd@[v]) (s := Sort.super sd@[u]).
  - eapply context_conversion_typing; [exact ih|exact w|].
    exact (conv_boundary_decl_typing look hty cv wfΓ).
  - apply type_Sort; [exact w|]. exact (wfsort_decl look hty cu).
  - apply conv_Sort;
      [exact w|exact (wfsort_decl look hty cv)|exact (wfsort_decl look hty cu)|].
    symmetry. exact (sort_decl hcmp).
Qed.

Lemma decl_term_at_left {Γ Δ b ty sd c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ b : ty ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ ty : tSort sd ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  Σ ⨾ Γ ,,, Δ@[u] ⊢ b@[v] : ty@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look hb hty cu cv hcmp wfΓ.
  destruct (ctx_instances_cc look (typing_wf_local hty) cu cv hcmp wfΓ)
    as [w ih].
  eapply type_Conv with (A := ty@[v]) (s := sd@[u]).
  - eapply context_conversion_typing; [exact ih|exact w|].
    exact (conv_boundary_decl_typing look hb cv wfΓ).
  - exact (conv_boundary_decl_typing look hty cu wfΓ).
  - eapply conv_Sym.
    pose proof (h := instance_conv_decl_ctx look hty cu cv hcmp wfΓ).
    cbn in h. exact h.
Qed.

(** Two SUBSTITUTIONS, related as the two instantiations of the declared
    context they fill.  A consumer that walks a declared context at both
    instances at once meets this shape rather than the one above: a projection's
    field type stands under the projections of the fields before it, and those
    record the instance, so the two substitutions differ.  The two steps are
    the instance congruence under the left substitution and the SUBSTITUTION
    congruence at the right instance, read in the left context.

    The declared type is at a sort, which is what makes the second step
    available: the right instance's term has to be read at the LEFT type, and
    [decl_type_at_left] does that by a sort move. *)
Theorem subst_instance_conv_decl2 {Γ Δ ss ss' X sd c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Δ ⊢ X : tSort sd ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Δ@[u] Δ@[v] ->
  @convSpec0 cf gc typing Σ Γ  (subst0 ss X@[u]) (subst0 ss' X@[v])
    (tSort sd@[u]).
Proof using wfΣ gc gcc positivity_stable.
  intros look hX cu cv hcmp wfΓ hsub.
  pose proof (hcmpS := hcmp). symmetry in hcmpS.
  destruct (ctx_instances_cc look (typing_wf_local hX) cv cu hcmpS wfΓ)
    as [wv ccv].
  eapply conv_Trans; [exact (wf_local_closed_context wfΓ)| |].
  - exact (subst_instance_conv_decl look hX cu cv hcmp wfΓ
             (conv_subslet2_left hsub)).
  - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
             (decl_type_at_left look hX cu cv hcmp wfΓ)).
Qed.

(** With no substitution at all: the shape [normal_instance_conv] had. *)
Corollary instance_conv_decl {Γ X A c decl u v} :
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ [] ⊢ X : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) v ->
  cmp_universe_instance (eq_universe Σ ) u v ->
  wf_local Σ Γ ->
  @convSpec0 cf gc typing Σ Γ  X@[u] X@[v] A@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros look hX cu cv hcmp wfΓ.
  pose proof (h := subst_instance_conv_decl (Γ := Γ) (ss := []) look hX cu cv
                     hcmp wfΓ (emptyslet _ _)).
  now rw !subst_empty in h.
Qed.

End SubstInstanceConv.

End AbstractPositivity.

Set Default Goal Selector "!".
