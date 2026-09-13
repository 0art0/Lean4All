(* Distributed under the terms of the MIT license. *)
(** * The typed universe-instance congruence.

    If two universe instances are equal, substituting one or the other into a
    well typed term gives two convertible terms:

      [(Σ.1, univs) ;;; Γ@[u] ⊢ t@[u] ≤s[Conv] t@[u'] : A@[u]]

    whenever [Σ ;;; Γ |- t : A] and [cmp_universe_instance (eq_universe _) u u'].

    This is what [cumul_Const]'s right half needs in [PCUICCumulTyping.v], and
    it is the reason [type_Prim] had to go: [cumulSpec0] has no [cumul_Prim],
    so a primitive array, whose universe [subst_instance] does move, had no
    congruence to appeal to.  With that rule commented out every typing rule
    has its counterpart in [cumulSpec0] and this is an ordinary induction.

    ** The one structural difficulty

    A congruence relates [t@[u]] to [t@[u']] IN THE CONTEXT [Γ@[u]].  Several
    rules of [cumulSpec0] ([cumul_Fix], [cumul_CoFix], and the branch premises
    of [cumul_Case]) carry typing premises for the RIGHT-hand side, which is
    [u']-substituted, and those premises must hold in the LEFT context
    [Γ@[u]].  [typing_subst_instance] gives them in [Γ@[u']] instead.

    The bridge is context conversion: [Γ@[u]] and [Γ@[u']] are convertible
    contexts, by this very congruence applied to each declaration's type, and
    [context_cumulativity_typing] then moves a typing from one to the other.
    That is not circular: the declarations of [Γ] come from the [wf_local]
    premise, so their congruences are induction hypotheses, available as the
    [Ptyping] component of [All_local_env (lift_typing1 TP) Γ].
    [ctx_conv_ui] below is that construction. *)
From Stdlib Require Import ssreflect ssrbool CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardCondition
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICUnivSubstitutionConv
  PCUICRenameTyp PCUICContextConversionTyp PCUICUnivSubstitutionTyp
  PCUICIndSpine PCUICValidity PCUICValidityFull.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(** The parameters of a [tCase] reach the induction inside a [ctx_inst], while
    [cumul_predicate] wants an [All3] over them at existentially quantified
    types.  These two turn one into the other. *)
Lemma ctx_inst_All {P : context -> term -> term -> Type} {Γ args Δ} :
  ctx_inst P Γ args Δ -> All (fun t => ∑ T, P Γ t T) args.
Proof.
  induction 1 as [| na t i inst Δ0 h c ih | na b t inst Δ0 c ih];
    [constructor|constructor|exact ih].
  - now exists t.
  - exact ih.
Qed.

Lemma all3_of_all {A C} {P : A -> Type} {Q : C -> C -> term -> Type}
      {f g : A -> C} {l : list A} :
  All P l ->
  (forall a, P a -> ∑ T, Q (f a) (g a) T) ->
  ∑ tys, All3 Q (map f l) (map g l) tys.
Proof.
  induction 1 as [|x l0 px pl ih]; intro h; [now exists []|].
  destruct (ih h) as [tys H]. destruct (h x px) as [T q].
  exists (T :: tys). now constructor.
Qed.

(** The same, for the branches, which reach the induction inside an [All2i]
    indexed by the constructor list. *)
Lemma all3_of_all2i {A B C} {Q : nat -> A -> B -> Type} {R : C -> C -> term -> Type}
      {f g : B -> C} {n} {l : list A} {l' : list B} :
  All2i Q n l l' ->
  (forall i x y, Q i x y -> ∑ T, R (f y) (g y) T) ->
  ∑ tys, All3 R (map f l') (map g l') tys.
Proof.
  induction 1 as [|i x y l0 l0' q qs ih]; intro h; [now exists []|].
  destruct (ih h) as [tys H]. destruct (h _ _ _ q) as [T r].
  exists (T :: tys). now constructor.
Qed.

(** [Conv] into any [pb], by applying symmetry twice. *)
Lemma cumul_conv_pb {cf} {Σ' : global_env_ext} {Γ pb t v A} :
  @cumulSpec0 cf typing Σ' Γ Conv t v A -> @cumulSpec0 cf typing Σ' Γ pb t v A.
Proof. intro h. now apply cumul_Sym, cumul_Sym. Qed.

Section UnivInstanceCongr.

Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf_ext_wk Σ}.

Local Definition wfΣ1 : wf Σ := wf_ext_wk_wf _ wfΣ.
Local Existing Instance wfΣ1.

(** VALIDITY, and the only thing it is used for: the two cases whose
    [cumulSpec0] counterpart is sort-pinned where the typing rule is not.
    [cumul_Lambda] and [cumul_LetIn] carry the sort of the codomain, which
    [type_Lambda] and [type_LetIn] do not, so this file has to supply it and
    only validity can.  Sections 116 to 118 of TO_REVIEW.md weigh the trade:
    what it buys is that [PCUICCumulTyping.cumulSpec0_typing] no longer needs
    validity at those two cases, and what it costs is this hypothesis, which
    that same proof then needs at [cumul_Const] instead, through this file.

    Validity is a THEOREM of this branch, [PCUICValidityFull.validity_global_of],
    since [type_Proj] carries the typing of its conclusion type (section 120 of
    TO_REVIEW.md).  So this costs no hypothesis at all.  It used to cost the
    environment-quantified [telescope_chain_app_env], because
    [typing_univ_instance_congr_decl] below instantiates this section at a
    DECLARATION's own universes rather than at the ambient ones, and validity
    at one universe context says nothing about validity at another; a theorem
    has no such difficulty. *)
Local Definition gv : validity_global Σ := validity_global_of (wfΣ := wfΣ1).

(** The two motives.  The conversion motive is trivial: this induction only
    ever recurses through [typing], and [type_Cumul]'s nested conversion
    derivation is moved by [cumulSpec0_subst_instance] rather than by an
    induction hypothesis. *)

Definition uic_pred (Γ : context) (t A : term) : Type :=
  forall u u' univs,
    consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    consistent_instance_ext (Σ.1, univs) Σ.2 u' ->
    cmp_universe_instance
      (compare_universe (global_ext_constraints (Σ.1, univs)) Conv) u u' ->
    @cumulSpec0 cf typing (Σ.1, univs) Γ@[u] Conv t@[u] t@[u'] A@[u].

Definition uic_cumul_pred (Γ : context) (pb : conv_pb) (t v A : term) : Type := unit.

Notation uic_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × uic_pred Γ' t T)%type) (only parsing).

(* ------------------------------------------------------------------------ *)
(** ** Forgetting the induction hypothesis                                   *)
(* ------------------------------------------------------------------------ *)

Lemma lt_fst {Γ j} : lift_typing1 uic_conj Γ j -> lift_typing1 (typing Σ) Γ j.
Proof using Type.
  intro X. eapply lift_typing_impl; [exact X|]. intros ?? H. exact H.1.
Qed.

Lemma wfl_fst {Γ} : All_local_env (lift_typing1 uic_conj) Γ -> wf_local Σ Γ.
Proof using Type.
  intro X. eapply All_local_env_impl; [exact X|]. intros ???. now apply lt_fst.
Qed.


(** Reading the two induction hypotheses out of a judgement.  The sort of a
    sort-pinned judgement is stored existentially, with an equation, so it
    takes a destruct to see that it is the one the rule names. *)
Lemma lt_univ_pred {Γ tm ty s r} :
  lift_typing1 uic_conj Γ (Judge tm ty (Some s) r) -> uic_pred Γ ty (tSort s).
Proof using Type.
  intros [_ (sX & hX & eX & _)]. cbn in eX. subst. exact hX.2.
Qed.

Lemma lt_univ_typing {Γ tm ty s r} :
  lift_typing1 uic_conj Γ (Judge tm ty (Some s) r) -> Σ ;;; Γ |- ty : tSort s.
Proof using Type.
  intros [_ (sX & hX & eX & _)]. cbn in eX. subst. exact hX.1.
Qed.

Lemma lt_term_pred {Γ tm ty ju r} :
  lift_typing1 uic_conj Γ (Judge (Some tm) ty ju r) -> uic_pred Γ tm ty.
Proof using Type. intros [h _]. exact h.2. Qed.

(* ------------------------------------------------------------------------ *)
(** ** Universe-level transport                                              *)
(* ------------------------------------------------------------------------ *)

(** The judgement transport, exactly [lt_su] of PCUICUnivSubstitutionTyp.v but
    starting from a bare [lift_typing1 (typing Σ)] rather than the conjoined
    relation, since here the induction hypothesis is not the one wanted. *)
Lemma lt_ui {Γ j u univs} :
  lift_typing1 (typing Σ) Γ j ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  lift_typing0 (typing (Σ.1, univs) Γ@[u])
    (Judge (option_map (subst_instance u) j.(j_term))
           (subst_instance u j.(j_typ))
           (option_map (subst_instance_sort u) j.(j_univ))
           j.(j_rel)).
Proof using All.
  intros X cu. destruct j as [tm ty univ rel]; cbn.
  eapply lift_typing_mapu with (f := subst_instance u) (fu := subst_instance_sort u).
  - eapply lift_typing_impl; [exact X|].
    intros t T HT. exact (typing_subst_instance (wfΣ := wfΣ) cu HT).
  - reflexivity.
  - intros r s. exact (relevance_subst_opt u r s).
Qed.

(** [Sort.super] is monotone; a local copy, since [compare_sort_super] lives
    in PCUICCumulTyping.v, downstream of this file. *)
Lemma cmp_sort_super {pb s s' φ} :
  compare_sort φ pb s s' -> compare_sort φ Cumul (Sort.super s) (Sort.super s').
Proof using Type.
  destruct pb; cbn; intro h; apply leq_sort_super; [now apply eq_leq_sort|exact h].
Qed.

(** A sort that types something is well formed after substitution. *)
Lemma wfsort_ui {Γ ty s u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  Σ ;;; Γ |- ty : tSort s -> wf_sort (Σ.1, univs) s@[u].
Proof using All.
  intros cu h. eapply (wf_sort_subst_instance Σ); [exact wfΣ1| |exact cu].
  eapply typing_wf_sort; [exact wfΣ1|exact h].
Qed.

(** Equal instances give equal sorts.  This is [compare_sort_substu], the
    [SubstUnivPreserving] instance for sorts, read at [Conv]. *)
Lemma sort_ui {s u u' univs} :
  cmp_universe_instance
    (compare_universe (global_ext_constraints (Σ.1, univs)) Conv) u u' ->
  compare_sort (global_ext_constraints (Σ.1, univs)) Conv s@[u] s@[u'].
Proof using cf Σ.
  intro h. now eapply (compare_sort_substu _ Conv).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The two [tCase] side-condition records                                *)
(*                                                                           *)
(*  The same proofs as [csc_su] and [cbt_su] in PCUICUnivSubstitutionTyp.v,   *)
(*  reading the plain typing out of the conjoined premise and substituting    *)
(*  with [typing_subst_instance] rather than using the induction hypothesis,  *)
(*  which here proves a conversion and not a typing.                          *)
(* ------------------------------------------------------------------------ *)

Lemma csc_ui {Γ ci p ps mdecl idecl indices u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 uic_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => uic_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_side_conditions (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs) Γ@[u] ci
    p@[u] (subst_instance_sort u ps) mdecl idecl (List.map (subst_instance u) indices)
    (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]).
Proof using All.
  intros isdecl Hside cu.
  destruct Hside as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  econstructor; tea.
  - now eapply subst_instance_wf_predicate.
  - destruct Σ as [Σ0 φ]; cbn in *.
    eapply (consistent_ext_trans Σ0 φ univs); tea.
  - rewrite -subst_instance_case_predicate_context -subst_instance_app_ctx.
    exact (wf_local_subst_instance (wfΣ := wfΣ) cu (wfl_fst wfpctx)).
  - now eapply is_allowed_elimination_subst_instance.
  - now apply relevance_subst.
  - pose proof (ctx_inst_conj_map Σ _ (Δ := Γ@[u]) (h := subst_instance u)
                  (H := subst_instance u) (H1 := subst_instance u)
                  ind_inst (fun t T hty _ => typing_subst_instance (wfΣ := wfΣ) cu hty)
                  eq_refl (fun d Ξ' => eq_refl)
                  (fun a Ξ' => subst_instance_subst_telescope u [a] 0 Ξ')) as cc.
    assert (etel : subst_instance u
                     (List.rev (subst_instance p.(puinst)
                        (ind_params mdecl ,,, ind_indices idecl : context)))
                 = List.rev (subst_instance (subst_instance u p.(puinst))
                        (ind_params mdecl ,,, ind_indices idecl : context))).
    { rewrite -rev_subst_instance. now rewrite subst_instance_two_context. }
    rewrite map_app etel in cc.
    exact cc.
Qed.

Lemma cbt_ui {Γ ci p ps mdecl idecl brs u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 uic_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => uic_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn))
    brs ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_branch_typing (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs) Γ@[u] ci
    p@[u] (subst_instance_sort u ps) mdecl idecl
    (it_mkLambda_or_LetIn
       (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]) (p@[u]).(preturn))
    (List.map (map_branch (subst_instance u) id) brs).
Proof using All.
  intros isdecl wfp Hbrty cu.
  destruct Hbrty as [wfbrs Hbrs].
  econstructor.
  - now eapply subst_instance_wf_branches.
  - rewrite -{1}(map_id idecl.(ind_ctors)).
    eapply All2i_map, (All2i_impl Hbrs).
    cbn -[case_branch_type case_branch_context case_predicate_context
          it_mkLambda_or_LetIn].
    intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
    split; [exact eqbctx|].
    rewrite -subst_instance_case_predicate_context.
    rewrite (subst_instance_case_branch_type (Σ := Σ) u ci mdecl idecl p
               (case_predicate_context ci.(ci_ind) mdecl idecl p) br i cdecl).
    cbn [map_pair fst snd].
    rewrite -subst_instance_app_ctx.
    split; [exact (wf_local_subst_instance (wfΣ := wfΣ) cu (wfl_fst wfbrctx))|].
    split.
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hbod.1).
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hbty.1).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The two substituted contexts are convertible                          *)
(*                                                                           *)
(*  See the header: several rules carry typing premises for the [u']-side in  *)
(*  the [u]-context, and this is the bridge.  The induction is over the       *)
(*  [wf_local] premise, so each declaration's congruence is an induction      *)
(*  hypothesis of the main induction, not a circular appeal to it.            *)
(* ------------------------------------------------------------------------ *)

Lemma ctx_conv_ui {Γ u u' univs}
  (cu : consistent_instance_ext (Σ.1, univs) Σ.2 u)
  (cu' : consistent_instance_ext (Σ.1, univs) Σ.2 u')
  (hcmp : cmp_universe_instance
            (compare_universe (global_ext_constraints (Σ.1, univs)) Conv) u u') :
  All_local_env (lift_typing1 uic_conj) Γ ->
  (wf_local (Σ.1, univs) Γ@[u] × cumul_ctx (Σ.1, univs) Γ@[u] Γ@[u'])%type.
Proof using All.
  intro X0.
  induction X0 using All_local_env_ind1; [split; constructor|].
  destruct IHX0 as [w ih].
  set (Σ' := (Σ.1, univs)) in *.
  rewrite !subst_instance_cons. split.
  { apply All_local_env_snoc; [exact w|]. exact (lt_ui (lt_fst X) cu). }
  constructor; [exact ih|].
  destruct decl as [na [b|] ty]; cbn in X |- *; rename X into hj.
  - (* a let-bound declaration *)
    destruct hj as [hb (s & hty & _ & rel)]. cbn in hb, hty.
    (* the type, at the left sort *)
    assert (cty : @cumulSpec0 cf typing Σ' Γ@[u] Conv ty@[u] ty@[u'] (tSort s@[u]))
      by exact (hty.2 _ _ _ cu cu' hcmp).
    assert (htyu' : Σ' ;;; Γ@[u] |- ty@[u'] : tSort s@[u]).
    { eapply type_Cumul with (A := tSort s@[u']) (s := Sort.super s@[u]).
      - eapply context_cumulativity_typing; [exact ih|exact w|].
        exact (typing_subst_instance (wfΣ := wfΣ) cu' hty.1).
      - apply type_Sort; [exact w|].
        exact (wfsort_ui cu hty.1).
      - apply cumul_Sort; [exact w| | |].
        + exact (wfsort_ui cu' hty.1).
        + exact (wfsort_ui cu hty.1).
        + cbn. apply eq_leq_sort. symmetry. now apply sort_ui. }
    eapply all_decls_alpha_vdef; [reflexivity| |].
    + split; [exact (hb.2 _ _ _ cu cu' hcmp)|].
      eapply type_Cumul with (A := ty@[u']) (s := s@[u]).
      * eapply context_cumulativity_typing; [exact ih|exact w|].
        exact (typing_subst_instance (wfΣ := wfΣ) cu' hb.1).
      * exact (typing_subst_instance (wfΣ := wfΣ) cu hty.1).
      * eapply cumul_Sym. exact cty.
    + split; [now apply cumul_conv_pb|exact htyu'].
  - (* an assumption *)
    destruct hj as [_ (s & hty & _ & rel)]. cbn in hty.
    eapply all_decls_alpha_vass; [reflexivity|].
    split.
    + apply (cumul_conv_pb (pb := Cumul)). exact (hty.2 _ _ _ cu cu' hcmp).
    + eapply type_Cumul with (A := tSort s@[u']) (s := Sort.super s@[u]).
      * eapply context_cumulativity_typing; [exact ih|exact w|].
        exact (typing_subst_instance (wfΣ := wfΣ) cu' hty.1).
      * apply type_Sort; [exact w|].
        exact (wfsort_ui cu hty.1).
      * apply cumul_Sort; [exact w| | |].
        { exact (wfsort_ui cu' hty.1). }
        { exact (wfsort_ui cu hty.1). }
        cbn. apply eq_leq_sort. symmetry. now apply sort_ui.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The fixpoint premises on the right-hand side                          *)
(*                                                                           *)
(*  [cumul_Fix] and [cumul_CoFix] type BOTH mfixpoints in the SAME context,   *)
(*  so the [u']-substituted definitions have to be typed in [Γ@[u]].          *)
(*  [typing_subst_instance] gives them in [Γ@[u']], and [ctx_conv_ui] plus    *)
(*  [context_cumulativity_wf_local] carries them over.                        *)
(* ------------------------------------------------------------------------ *)

(** The two decidable fixpoint checks travel with the instance. *)
Lemma wf_fixpoint_ui {Σ0 : global_env} {mfix u} :
  wf_fixpoint Σ0 mfix -> wf_fixpoint Σ0 mfix@[u].
Proof using Type.
  intro h. red. rewrite -h. unfold wf_fixpoint, wf_fixpoint_gen.
  cbn. f_equal.
  { rewrite forallb_map. apply forallb_ext.
    intro d. cbn. destruct (dbody d) => //. }
  rewrite map_map_compose. now rewrite subst_instance_check_one_fix.
Qed.

Lemma wf_cofixpoint_ui {Σ0 : global_env} {mfix u} :
  wf_cofixpoint Σ0 mfix -> wf_cofixpoint Σ0 mfix@[u].
Proof using Type.
  intro h. red. rewrite -h. unfold wf_cofixpoint, wf_cofixpoint_gen.
  cbn. rewrite map_map_compose. now rewrite subst_instance_check_one_cofix.
Qed.

Section FixPremises.
Context {Γ : context} {mfix : list (def term)} {u u' : Instance.t}
        {univs : universes_decl}
        (cu : consistent_instance_ext (Σ.1, univs) Σ.2 u)
        (cu' : consistent_instance_ext (Σ.1, univs) Σ.2 u')
        (hcmp : cmp_universe_instance
                  (compare_universe (global_ext_constraints (Σ.1, univs)) Conv) u u')
        (wfΓ : All_local_env (lift_typing1 uic_conj) Γ).

Lemma on_def_type_ui :
  All (on_def_type (lift_typing1 uic_conj) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing (Σ.1, univs))) Γ@[u]) mfix@[u'].
Proof using All.
  intro H. destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
  apply All_map. eapply All_impl; [exact H|].
  intros d Hd. unfold on_def_type in *.
  pose proof (h := lt_ui (j := j_vass d.(dname) d.(dtype)) (lt_fst Hd) cu').
  cbn [j_term j_typ j_univ j_rel option_map] in h.
  eapply lift_typing_impl; [exact h|].
  intros t T ht. exact (context_cumulativity_typing hctx w ht).
Qed.

Lemma on_def_body_ui :
  All_local_env (lift_typing1 uic_conj) (Γ ,,, fix_context mfix) ->
  All (on_def_body (lift_typing1 uic_conj) (fix_context mfix) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing (Σ.1, univs)))
         (fix_context mfix@[u']) Γ@[u]) mfix@[u'].
Proof using All.
  intros wfx H. destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
  assert (wfl' : wf_local (Σ.1, univs) (Γ@[u'] ,,, fix_context mfix@[u'])).
  { pose proof (h := wf_local_subst_instance (wfΣ := wfΣ) cu' (wfl_fst wfx)).
    now rewrite subst_instance_app_ctx fix_context_subst_instance in h. }
  destruct (context_cumulativity_wf_local (Ξ := fix_context mfix@[u'])
              hctx w wfl') as [wx hx].
  apply All_map. eapply All_impl; [exact H|].
  intros d Hd. unfold on_def_body in *.
  pose proof (h := lt_ui (lt_fst Hd) cu').
  cbn [j_term j_typ j_univ j_rel option_map] in h.
  rewrite subst_instance_app_ctx fix_context_subst_instance in h.
  rewrite subst_instance_lift fix_context_length in h.
  rewrite fix_context_length length_map.
  eapply lift_typing_impl; [exact h|].
  intros t T ht. exact (context_cumulativity_typing hx wx ht).
Qed.

End FixPremises.

(* ------------------------------------------------------------------------ *)
(** ** The induction                                                         *)
(* ------------------------------------------------------------------------ *)

Lemma typing_univ_instance_congr_all :
  (forall Γ t A, Σ ;;; Γ |- t : A -> uic_pred Γ t A)
  × (forall Γ pb t v A, @cumulSpec0 cf typing Σ Γ pb t v A -> uic_cumul_pred Γ pb t v A).
Proof using All.
  apply (typing_cumulSpec0_ind Σ uic_pred uic_cumul_pred).

  (* T1. type_Rel: both sides are the same [tRel n]; [cumul_Refl]. *)
  - intros Γ n decl wfΓ isdecl u u' univs cu cu' hcmp.
    cbn. apply cumul_Refl.
    eapply (typing_subst_instance (wfΣ := wfΣ) (Γ := Γ) (t := tRel n) cu).
    now eapply type_Rel; [exact (wfl_fst wfΓ)|].
  (* T2. type_Sort.  [cumul_Sort] concludes at [tSort (Sort.super s@[u'])],
     while the goal is at [tSort (Sort.super s@[u])]; the two are equal sorts,
     so [cumul_Cumul] over a second [cumul_Sort] moves the type index. *)
  - intros Γ s wfΓ ws u u' univs cu cu' hcmp.
    cbn. rewrite subst_instance_univ_super.
    pose proof (wfl := wf_local_subst_instance (wfΣ := wfΣ) cu (wfl_fst wfΓ)).
    assert (wsu : wf_sort (Σ.1, univs) s@[u])
      by (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1).
    assert (wsu' : wf_sort (Σ.1, univs) s@[u'])
      by (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1).
    eapply cumul_Cumul with (A := tSort (Sort.super s@[u']))
                            (s := Sort.super (Sort.super s@[u])).
    + apply cumul_Sort; tas. now apply sort_ui.
    + apply type_Sort; [exact wfl|now apply wf_sort_super].
    + apply cumul_Sort; [exact wfl|now apply wf_sort_super|now apply wf_sort_super|].
      apply (cmp_sort_super (pb := Conv)). symmetry. now apply sort_ui.
  (* T3. type_Prod.  [cumul_Prod] at [s1@[u]] and [s2@[u]]; the conclusion
     type matches by [product_subst_instance]. *)
  - intros Γ na A B s1 s2 X hB ihB u u' univs cu cu' hcmp.
    cbn. rewrite product_subst_instance.
    eapply cumul_Prod.
    + reflexivity.
    + exact (lt_ui (j := j_vass_s na A s1) (lt_fst X) cu).
    + exact (lt_univ_pred (s := s1) X _ _ _ cu cu' hcmp).
    + specialize (ihB _ _ _ cu cu' hcmp).
      now rewrite subst_instance_cons in ihB.
  (* T4. type_Lambda.  [cumul_Lambda] is sort-pinned where [type_Lambda] is
     not, so the sort is read off the existential the judgement stores. *)
  - intros Γ na A t B X ht iht u u' univs cu cu' hcmp.
    destruct X as [_ (sA & hA & _ & rA)].
    assert (Xs : lift_typing1 uic_conj Γ (Judge None A (Some sA) (Some na.(binder_relevance)))).
    { split; [exact tt|]. exists sA. now repeat split. }
    destruct (validity_mod gv ht) as (_ & sB & hBs & _). cbn in hBs.
    cbn. eapply cumul_Lambda.
    + reflexivity.
    + exact (lt_ui (j := j_vass_s na A sA) (lt_fst Xs) cu).
    + exact (lt_univ_pred (s := sA) Xs _ _ _ cu cu' hcmp).
    + pose proof (typing_subst_instance (wfΣ := wfΣ) cu hBs) as hBu.
      rewrite subst_instance_cons in hBu. exact hBu.
    + specialize (iht _ _ _ cu cu' hcmp).
      now rewrite subst_instance_cons in iht.
  (* T5. type_LetIn.  Same sort-pinning as T4, plus the body's own congruence. *)
  - intros Γ na b B t A X ht iht u u' univs cu cu' hcmp.
    destruct X as [hb (sB & hB & _ & rB)].
    assert (Xs : lift_typing1 uic_conj Γ (Judge (Some b) B (Some sB) (Some na.(binder_relevance)))).
    { split; [exact hb|]. exists sB. now repeat split. }
    destruct (validity_mod gv ht) as (_ & sA & hAs & _). cbn in hAs.
    cbn. eapply cumul_LetIn.
    + reflexivity.
    + exact (lt_ui (j := Judge (Some b) B (Some sB) (Some na.(binder_relevance)))
                   (lt_fst Xs) cu).
    + exact (hb.2 _ _ _ cu cu' hcmp).
    + exact (lt_univ_pred (s := sB) Xs _ _ _ cu cu' hcmp).
    + pose proof (typing_subst_instance (wfΣ := wfΣ) cu hAs) as hAu.
      rewrite subst_instance_cons in hAu. exact hAu.
    + specialize (iht _ _ _ cu cu' hcmp).
      now rewrite subst_instance_cons in iht.
  (* T6. type_App.  [cumul_App] carries the same paranoid premise as
     [type_App], and the conclusion type matches by [subst_instance_subst]. *)
  - intros Γ t na A B s v hty ihty ht iht hv ihv u u' univs cu cu' hcmp.
    cbn. rewrite subst_instance_subst. cbn.
    eapply cumul_App.
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hty).
    + exact (iht _ _ _ cu cu' hcmp).
    + exact (ihv _ _ _ cu cu' hcmp).
  (* T7. type_Const.  This is [cumul_Const] itself, at the two composed
     instances; [subst_instance_two] identifies the conclusion types. *)
  - intros Γ cst ui decl wfΓ isdecl hcons u u' univs cu cu' hcmp.
    cbn. rewrite subst_instance_two.
    eapply cumul_Const.
    + exact (wf_local_subst_instance (wfΣ := wfΣ) cu (wfl_fst wfΓ)).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + now eapply subst_equal_inst_inst; [tc|].
  (* T8. type_Ind.  This is [cumul_Ind] itself, the rule being bare:
     its conclusion type is the declaration's [ind_type] at the instance, and
     [subst_instance_two] identifies it with the goal's. *)
  - intros Γ ind ui mdecl idecl wfΓ isdecl hcons u u' univs cu cu' hcmp.
    cbn. rewrite subst_instance_two.
    assert (hc : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes) ui@[u]).
    { destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea. }
    assert (hc' : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes) ui@[u']).
    { destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea. }
    eapply (cumul_Ind _ _ _ _ ind ui@[u] ui@[u']); tea.
    + exact (wf_local_subst_instance (wfΣ := wfΣ) cu (wfl_fst wfΓ)).
    + now eapply subst_equal_inst_inst; [tc|].
  (* T9. type_Construct.  [cumul_Construct], bare, after pushing the outer
     instance through [type_of_constructor]. *)
  - intros Γ ind i ui mdecl idecl cdecl wfΓ isdecl hcons u u' univs cu cu' hcmp.
    assert (hc : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes) ui@[u]).
    { destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea. }
    assert (hc' : consistent_instance_ext (Σ.1, univs) mdecl.(ind_universes) ui@[u']).
    { destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea. }
    assert (e : (type_of_constructor mdecl cdecl (ind, i) ui)@[u]
                = type_of_constructor mdecl cdecl (ind, i) ui@[u]).
    { unfold type_of_constructor; cbn.
      now rewrite subst_instance_subst subst_instance_two
        [(inds _ _ _)@[u]]subst_instance_inds. }
    cbn [subst_instance subst_instance_constr]. rewrite e.
    eapply (cumul_Construct _ _ _ _ ind i ui@[u] ui@[u']); tea.
    + exact (wf_local_subst_instance (wfΣ := wfΣ) cu (wfl_fst wfΓ)).
    + now eapply subst_equal_inst_inst; [tc|].
  (* T10. type_Case.  The one case where the contexts of [typing] and of
     [cumulSpec0] differ: [type_Case] states them as [case_predicate_context]
     and [case_branch_context], built from the global declaration, while
     [cumul_predicate] and [cumul_branches] state them as
     [inst_case_predicate_context] and [inst_case_branch_context], built from
     the predicate's own [pcontext].  [case_predicate_context_eq] and
     [case_branch_context_eq] (Typing/PCUICRenameTyp.v) say the two are equal,
     given exactly the [conv_pctx] field of [case_side_conditions] and the
     per-branch [eq_context_upto_names] of [case_branch_typing]. *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty u u' univs cu cu' hcmp.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    cbn [subst_instance subst_instance_constr].
    rewrite subst_instance_mkApps map_app.
    rewrite subst_instance_it_mkLambda_or_LetIn epctx.
    (* The parameters, out of the [ctx_inst]. *)
    destruct (all3_of_all (f := subst_instance u) (g := subst_instance u')
                (Q := fun t t' T => @cumulSpec0 cf typing (Σ.1, univs) Γ@[u] Conv t t' T)
                (All_app (ctx_inst_All ind_inst)).1
                (fun a Ha => (Ha.π1@[u]; Ha.π2.2 _ _ _ cu cu' hcmp)))
      as [pty hpty].
    (* The branches, out of the [All2i].  Both are built BEFORE the rule is
       applied, so that the existentially quantified type lists of
       [cumul_predicate] and [cumul_branches] are known when its premises are
       unified. *)
    pose proof (Hbrty0 := Hbrty). destruct Hbrty0 as [wfbrs Hbrs].
    destruct (all3_of_all2i (f := map_branch (subst_instance u) id)
                (g := map_branch (subst_instance u') id)
                (R := cumul_branch
                        (fun Δ t v A => @cumulSpec0 cf typing (Σ.1, univs) Δ Conv t v A)
                        Γ@[u] p@[u])
                Hbrs
                ltac:(intros i cdecl br (eqbctx & wfbrctx & hbod & hbty);
                      pose proof (hb := hbod.2 _ _ _ cu cu' hcmp);
                      rewrite case_branch_type_fst in hb;
                      rewrite (case_branch_context_eq eqbctx) in hb;
                      rewrite subst_instance_app_ctx
                              inst_case_branch_context_subst_instance in hb;
                      eexists; split; [reflexivity|exact hb]))
      as [btys hbtys].
    (* The FOUR MIRROR premises of [cumul_Case], at [p@[u']].  They are
       [type_Case]'s own premises instantiated at [u'], which puts them in
       [Γ@[u']] while the rule states them in [Γ@[u]]; [ctx_conv_ui] relates
       the two contexts and the three plain transports of
       Typing/PCUICContextConversionTyp.v move the derivations across, over
       the common suffix in the predicate case.  The mirrors carry their own
       sort [ps@[u']], which is why the rule quantifies [ps'] separately.
       Section 124 of TO_REVIEW.md. *)
    assert (wfΓctx : All_local_env (lift_typing1 uic_conj) Γ)
      by exact (fst (All_local_env_app_inv wfpctx)).
    destruct (ctx_conv_ui cu cu' hcmp wfΓctx) as [wu hctxu].
    assert (epctx' : predctx@[u'] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u'])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u').
    pose proof (Hside_u' := csc_ui isdecl Hside cu').
    pose proof (Hbrty_u' := cbt_ui isdecl wfp Hbrty cu').
    pose proof (Hpret_u' := typing_subst_instance (wfΣ := wfΣ) cu' Hpret).
    rewrite subst_instance_app_ctx epctx' in Hpret_u'.
    pose proof (Hside_u'0 := Hside_u').
    destruct Hside_u'0
      as [eq_npars_u wfp_u cup_u wfpctx_u conv_pctx_u isallowed_u Her_u
          ind_inst_u iscof_u].
    destruct (context_cumulativity_wf_local hctxu wu wfpctx_u) as [wu' hctxu'].
    eapply cumul_Case.
    + exact isdecl.
    + rewrite -epctx -subst_instance_app_ctx.
      exact (typing_subst_instance (wfΣ := wfΣ) cu Hpret).
    + exact (csc_ui isdecl Hside cu).
    + exact (cbt_ui isdecl wfp Hbrty cu).
    + exact (context_cumulativity_typing hctxu' wu' Hpret_u').
    + exact (csc_cumul_ctx Hside_u' hctxu wu).
    + exact (cbt_cumul_ctx Hbrty_u' hctxu wu).
    + (* cumul_predicate *)
      refine (hpty, (_, (_, _))).
      * now eapply subst_equal_inst_inst; [tc|].
      * reflexivity.
      * pose proof (h := IHpret _ _ _ cu cu' hcmp).
        rewrite subst_instance_app_ctx epctx in h.
        assert (cp' : eq_context_upto_names (p@[u]).(pcontext)
                        (ind_predicate_context ci.(ci_ind) mdecl idecl))
          by exact conv_pctx.
        assert (e2 : case_predicate_context ci.(ci_ind) mdecl idecl p@[u]
                     = inst_case_predicate_context p@[u])
          by exact (case_predicate_context_eq cp').
        rewrite e2 in h. exact h.
    + specialize (IHc _ _ _ cu cu' hcmp).
      rewrite subst_instance_mkApps map_app in IHc. exact IHc.
    + exact hbtys.

  (* T11. type_Proj.  [cumul_Proj]; the projection type moves by
     [subst_instance_subst] and [subst_instance_two].  Both rules are
     sort-pinned now, so the premise is the typing rule's own, moved by the
     same two rewrites as the conclusion type. *)
  - intros Γ p c ui mdecl idecl cdecl pdecl args sp isdecl hc ihc hlen hs ihs
      u u' univs cu cu' hcmp.
    assert (e : (c :: List.rev args)@[u] = c@[u] :: List.rev (args@[u]))
      by (cbn; f_equal; apply map_rev).
    pose proof (hspu := typing_subst_instance (wfΣ := wfΣ) cu hs).
    cbn in hspu. rewrite subst_instance_subst subst_instance_two e in hspu.
    cbn. rewrite subst_instance_subst subst_instance_two.
    rewrite e.
    eapply cumul_Proj; tea.
    + rewrite map_length //.
    + specialize (ihc _ _ _ cu cu' hcmp).
      now rewrite subst_instance_mkApps /= in ihc.
  (* T12. type_Fix.  [cumul_Fix] types both mfixpoints in [Γ@[u]]; the
     right-hand premises come from [on_def_type_ui] / [on_def_body_ui], and
     the guard for the right-hand mfixpoint from [guard_context_cumulativity]
     over the same context conversion. *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix
      u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    cbn.
    change ((dtype decl)@[u])
      with (dtype (map_def (subst_instance u) (subst_instance u) decl)).
    eapply cumul_Fix.
    + rewrite nth_error_map hdecl //.
    + exact w.
    + eapply fix_guard_subst_instance; tea.
    + eapply guard_context_cumulativity; [exact (cumul_ctx_pb_undec hctx)|].
      eapply fix_guard_subst_instance; tea.
    + apply All_map. eapply All_impl; [exact hmfixt|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_ui (j := j_vass d.(dname) d.(dtype)) (lt_fst Hd) cu).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros d Hd. unfold on_def_body in *.
      pose proof (h := lt_ui (lt_fst Hd) cu).
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rewrite subst_instance_app_ctx fix_context_subst_instance in h.
      rewrite subst_instance_lift fix_context_length in h.
      rewrite fix_context_length length_map. exact h.
    + exact (on_def_type_ui cu cu' hcmp wfΓ hmfixt).
    + exact (on_def_body_ui cu cu' hcmp wfΓ wffixctx hmfixb).
    + exact (wf_fixpoint_ui wffix).
    + exact (wf_fixpoint_ui wffix).
    + (* the pointwise congruence *)
      apply All2_map. eapply All_All2; [exact (All_prod _ _ _ _ hmfixt hmfixb)|].
      intros d [Hdt Hdb]. unfold on_def_type, on_def_body in Hdt, Hdb.
      destruct Hdt as [_ (sd & hdt & _ & _)]; cbn in hdt.
      exists sd@[u]. repeat split.
      { exact (hdt.2 _ _ _ cu cu' hcmp). }
      { pose proof (hb := lt_term_pred Hdb _ _ _ cu cu' hcmp).
        cbn in hb.
        rewrite subst_instance_app_ctx fix_context_subst_instance in hb.
        rewrite subst_instance_lift fix_context_length in hb.
        rewrite fix_context_length length_map. exact hb. }
  (* T13. type_CoFix.  [cumul_CoFix] types both mfixpoints in [Γ@[u]]; the
     right-hand premises come from [on_def_type_ui] / [on_def_body_ui], and
     the guard for the right-hand mfixpoint from [guard_context_cumulativity]
     over the same context conversion. *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix
      u u' univs cu cu' hcmp.
    destruct (ctx_conv_ui cu cu' hcmp wfΓ) as [w hctx].
    cbn.
    change ((dtype decl)@[u])
      with (dtype (map_def (subst_instance u) (subst_instance u) decl)).
    eapply cumul_CoFix.
    + rewrite nth_error_map hdecl //.
    + exact w.
    + eapply cofix_guard_subst_instance; tea.
    + eapply guard_context_cumulativity; [exact (cumul_ctx_pb_undec hctx)|].
      eapply cofix_guard_subst_instance; tea.
    + apply All_map. eapply All_impl; [exact hmfixt|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_ui (j := j_vass d.(dname) d.(dtype)) (lt_fst Hd) cu).
    + apply All_map. eapply All_impl; [exact hmfixb|].
      intros d Hd. unfold on_def_body in *.
      pose proof (h := lt_ui (lt_fst Hd) cu).
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rewrite subst_instance_app_ctx fix_context_subst_instance in h.
      rewrite subst_instance_lift fix_context_length in h.
      rewrite fix_context_length length_map. exact h.
    + exact (on_def_type_ui cu cu' hcmp wfΓ hmfixt).
    + exact (on_def_body_ui cu cu' hcmp wfΓ wffixctx hmfixb).
    + exact (wf_cofixpoint_ui wffix).
    + exact (wf_cofixpoint_ui wffix).
    + (* the pointwise congruence *)
      apply All2_map. eapply All_All2; [exact (All_prod _ _ _ _ hmfixt hmfixb)|].
      intros d [Hdt Hdb]. unfold on_def_type, on_def_body in Hdt, Hdb.
      destruct Hdt as [_ (sd & hdt & _ & _)]; cbn in hdt.
      exists sd@[u]. repeat split.
      { exact (hdt.2 _ _ _ cu cu' hcmp). }
      { pose proof (hb := lt_term_pred Hdb _ _ _ cu cu' hcmp).
        cbn in hb.
        rewrite subst_instance_app_ctx fix_context_subst_instance in hb.
        rewrite subst_instance_lift fix_context_length in hb.
        rewrite fix_context_length length_map. exact hb. }
  (* T14. type_Cumul.  The nested conversion derivation is moved by
     [cumulSpec0_subst_instance], not by an induction hypothesis; this is why
     the conversion motive of this induction can be [unit]. *)
  - intros Γ t A B s ht iht hB ihB cum _ u u' univs cu cu' hcmp.
    eapply cumul_Cumul with (A := A@[u]) (s := s@[u]).
    + exact (iht _ _ _ cu cu' hcmp).
    + exact (typing_subst_instance (wfΣ := wfΣ) cu hB).
    + exact (cumulSpec0_subst_instance (wfΣ := wfΣ) cu cum).

  (* the 29 conversion cases are all trivial: the motive is [unit] *)
  (* The 29 conversion cases: the motive is [unit]. *)
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
  - intros; exact tt.
Qed.

(** ** The convenient corollary *)

Lemma typing_univ_instance_congr {Γ t A u u' univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u' ->
  cmp_universe_instance
    (compare_universe (global_ext_constraints (Σ.1, univs)) Conv) u u' ->
  Σ ;;; Γ |- t : A ->
  @cumulSpec0 cf typing (Σ.1, univs) Γ@[u] Conv t@[u] t@[u'] A@[u].
Proof using All.
  intros cu cu' hcmp h.
  exact (fst typing_univ_instance_congr_all _ _ _ h _ _ _ cu cu' hcmp).
Qed.

End UnivInstanceCongr.

(* ------------------------------------------------------------------------ *)
(** * The declaration-level corollary                                        *)
(* ------------------------------------------------------------------------ *)

(** Stated the way [cumul_Const]'s right half needs it: at a declaration's own
    universes, so that [wf_ext_wk] comes from
    [weaken_lookup_on_global_env'] rather than being assumed. *)
Lemma typing_univ_instance_congr_decl {cf : checker_flags}
  (Σ : global_env_ext) Γ t A c decl u u' :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ;;; Γ |- t : A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u' ->
  cmp_universe_instance (compare_universe (global_ext_constraints Σ) Conv) u u' ->
  @cumulSpec0 cf typing Σ Γ@[u] Conv t@[u] t@[u'] A@[u].
Proof.
  destruct Σ as [Σ0 φ]. intros wfΣ look h cu cu' hcmp.
  unshelve eapply (typing_univ_instance_congr
                     (Σ := (Σ0, universes_decl_of_decl decl)) (univs := φ)
                     cu cu' hcmp h).
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.
