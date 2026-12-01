(* Distributed under the terms of the MIT license. *)
(** Simultaneous universe substitution for typing and typed conversion.
   [wf_ext_wk] supplies the environment conditions; unlike term substitution,
   the transport also maps sort indices. *)
From Stdlib Require Import ssreflect ssrbool CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes uGraph.
(* [PCUICReduction] is DROPPED from the import list, as in
   [Conversion/PCUICUnivSubstitutionConv.v]: it is the legacy reduction theory,
   stated for the unannotated syntax, and nothing here reads it. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardSpecification
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICUnivSubstitutionConv PCUICFixObligationSubst.
From MetaRocq.PCUIC Require Import PCUICStringShape.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section SubstInstanceTyping.

Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {Σ : global_env_ext} {wfΣ : wf_ext_wk Σ}.

Local Definition wfΣ1 : wf Σ := wf_ext_wk_wf _ wfΣ.
Local Existing Instance wfΣ1.

(** The two motives.  Unlike renaming and instantiation, the conversion motive
    needs no [is_closed_context Γ]: the only rule of [convSpec0] with an
    openness premise is [conv_Trans], which carries [is_closed_context Γ]
    itself, and [on_free_vars_ctx_subst_instance] turns it into the
    [is_closed_context Γ@[u]] the conclusion wants.  So openness never has to
    be threaded through this induction at all. *)

Definition su_typing_pred (Γ : context) (t A : term) : Type :=
  forall u univs, consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    (Σ.1, univs) ⨾ Γ@[u] ⊢ t@[u] : A@[u].

Definition su_conv_pred (Γ : context)  (t v A : term) : Type :=
  forall u univs, consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    @convSpec0 cf gc typing (Σ.1, univs) Γ@[u]  t@[u] v@[u] A@[u].

Abbreviation su_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × su_typing_pred Γ' t T)%type) (only parsing).

(* ------------------------------------------------------------------------ *)
(** ** Transporting the nested premises                                      *)
(* ------------------------------------------------------------------------ *)

(** The universe-substitution replacement for [lt_conj_map]: same job, but the
    judgement's sort moves with everything else, so it goes through
    [lift_typing_mapu] rather than [lift_typing_map]. *)
Lemma lt_su {Γ j u univs} :
  lift_typing1 su_conj Γ j ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  lift_typing0 (typing (Σ.1, univs) Γ@[u])
    (Judge (option_map (subst_instance u) j.(j_term))
           j.(j_typ)@[u]
           (option_map (subst_instance_sort u) j.(j_univ))
           j.(j_rel)).
Proof using All.
  intros X cu. destruct j as [tm ty univ rel]; cbn.
  eapply lift_typing_mapu with (f := subst_instance u) (fu := subst_instance_sort u).
  - eapply lift_typing_impl; [exact X|].
    intros t T HT. exact (HT.2 _ _ cu).
  - reflexivity.
  - intros r s. exact (relevance_subst_opt u r s).
Qed.

Lemma wfl_su {Ξ u univs} :
  All_local_env (lift_typing1 su_conj) Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  wf_local (Σ.1, univs) Ξ@[u].
Proof using All.
  intros X cu.
  induction X using All_local_env_ind1; [constructor|].
  rw subst_instance_cons. apply All_local_env_snoc; [assumption|].
  exact (lt_su X cu).
Qed.

(** [is_relevant] and [is_irrelevant] each store one sort, which
    [is_relevant_conj_map] would have to keep fixed; [relevance_subst] is what
    moves it. *)
Lemma is_relevant_su {Γ A u univs} :
  is_relevant (fun (_ : global_env_ext) Δ t T => su_conj Δ t T) Σ Γ A ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  is_relevant typing (Σ.1, univs) Γ@[u] A@[u].
Proof using All.
  intros [s [[_ HP] [Hr]]] cu. exists (subst_instance_sort u s). split.
  - exact (HP _ _ cu).
  - constructor. now apply relevance_subst.
Qed.

Lemma is_irrelevant_su {Γ A u univs} :
  is_irrelevant (fun (_ : global_env_ext) Δ t T => su_conj Δ t T) Σ Γ A ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  is_irrelevant typing (Σ.1, univs) Γ@[u] A@[u].
Proof using All.
  intros [s [[_ HP] [Hr]]] cu. exists (subst_instance_sort u s). split.
  - exact (HP _ _ cu).
  - constructor. now apply relevance_subst.
Qed.

(** The comparison of two instances up to a variance is stable under an
    instance, position by position. *)
Lemma cuiv_su {v ui ui' u univs} :
  cmp_universe_instance_variance (eq_universe Σ) v ui ui' ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  cmp_universe_instance_variance (eq_universe (global_ext_constraints (Σ.1, univs))) v ui@[u] ui'@[u].
Proof using All.
  intros hcmp cu. unfold cmp_universe_instance_variance in *.
  induction hcmp; cbn; constructor; [|assumption].
  match goal with H : cmp_universe_variance _ ?vx _ _ |- _ => destruct vx; cbn in *; [exact I|..] end.
  all: eapply eq_universe_subst_instance; [|eassumption].
  all: now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
Qed.

(** A walk along a telescope, transported.  [PCUICCumulSize.ctx_inst_conj_map]
    cannot serve here: its [hcons] hypothesis asks that the context map send a
    cons to [map_decl h], the map that rebuilds a declaration from a map on
    TERMS, and a universe instance also moves the sort the declaration records,
    so it sends it to [map_decl_su].  That is the only difference, and it is
    cheaper to walk the telescope again here than to give the generic lemma a
    sort function that every other caller would have to instantiate with the
    identity. *)
Lemma ctx_inst_su {Γ args Ξ u univs} :
  ctx_inst (Prop_local_conj (typing Σ) su_typing_pred) Γ args Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  ctx_inst (typing (Σ.1, univs)) Γ@[u] (List.map (subst_instance u) args) Ξ@[u].
Proof using All.
  intros X cu.
  induction X as [|na s t i inst Ξ' Hty X ih|na s b t inst Ξ' X ih].
  - constructor.
  - rw subst_instance_context_cons /=. constructor.
    + exact (Hty.2 _ _ cu).
    + rw -(subst_instance_subst_telescope u [i] 0 Ξ'). exact ih.
  - rw subst_instance_context_cons /=. constructor.
    rw -(subst_instance_subst_telescope u [b] 0 Ξ'). exact ih.
Qed.

(** The same walk, comparing two argument lists: this is what the congruences of
    a saturated node carry. *)
Lemma conv_ctx_inst_su {Γ args args' Ξ u univs} :
  conv_ctx_inst
    (fun Δ => Prop_local_conj (convSpec0 typing Σ Δ)
                (su_conv_pred Δ )) Γ args args' Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  conv_ctx_inst
    (fun Δ t v A => @convSpec0 cf gc typing (Σ.1, univs) Δ  t v A) Γ@[u]
    (List.map (subst_instance u) args) (List.map (subst_instance u) args') Ξ@[u].
Proof using All.
  intros X cu.
  induction X as [|na s t i i' inst inst' Ξ' Hc X ih|na s b t inst inst' Ξ' X ih].
  - constructor.
  - rw subst_instance_context_cons /=. constructor.
    + exact (Hc.2 _ _ cu).
    + rw -(subst_instance_subst_telescope u [i] 0 Ξ'). exact ih.
  - rw subst_instance_context_cons /=. constructor.
    rw -(subst_instance_subst_telescope u [b] 0 Ξ'). exact ih.
Qed.

(** ** The two [tCase] side-condition records *)

Lemma csc_su {Γ ci p ps mdecl idecl indices u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_side_conditions (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs) Γ@[u] ci
    p@[u] (subst_instance_sort u ps) mdecl idecl (List.map (subst_instance u) indices)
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
    exact (wfl_su wfpctx cu).
  - now eapply is_allowed_ind_elimination_subst_instance.
  - now apply relevance_subst.
  - pose proof (c := ctx_inst_su ind_inst cu).
    assert (etel : subst_instance u
                     (List.rev (subst_instance p.(puinst)
                        (ind_params mdecl ,,, ind_indices idecl : context)))
                 = List.rev (subst_instance (subst_instance u p.(puinst))
                        (ind_params mdecl ,,, ind_indices idecl : context))).
    { rw -rev_subst_instance. now rw subst_instance_two_context. }
    rw map_app etel in c.
    exact c.
  (* the two equations the record now carries, at the instance *)
  - by rw /= indices_eq.
  - by rw /= sort_eq.
Qed.

Lemma cbt_su {Γ ci p ps mdecl idecl brs u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p)
    brs ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_branch_typing (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs) Γ@[u] ci
    p@[u] (subst_instance_sort u ps) mdecl idecl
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
    split; [exact (wfl_su wfbrctx cu)|].
    split.
    + exact (hbod.2 _ _ cu).
    + exact (hbty.2 _ _ cu).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The [conv_iota_irrel] case, split off as its own lemma               *)
(* ------------------------------------------------------------------------ *)

Lemma conv_iota_irrel_subst_instance :
  forall Γ  ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    (forall s', is_allowed_ind_elimination idecl.(ind_kelim) s') ->
    constructor_fields_are_proofs cdecl = true ->
    Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    su_typing_pred Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    is_irrelevant (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T) Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
    Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
    su_typing_pred (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
    su_typing_pred Γ (case_type predctx p indices c) (tSort ps) ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    @convSpec0 cf gc typing Σ (Γ ,,, cbty.1)
      (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
    su_conv_pred (Γ ,,, cbty.1)
      (lift0 #|cbty.1| (case_type predctx p indices c)) cbty.2 (tSort s) ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(pindices) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    su_conv_pred Γ  (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
      (case_type predctx p indices c).
Proof using All.
  intros Γ  ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl hindrel helim hfields
    ht iht hirr hret ihret Hside Hbrty hres ihres hnthc hnthbr cbty hconv ihconv ci_br
    get_proj u univs cu.
  pose proof Hside as Hside0.
  destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst
                      iscof no_projs indices_eq sort_eq].
  pose proof Hbrty as Hbrty0.
  destruct Hbrty0 as [wf_brs brs_ty].
  pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [halpha [hwfbrctx _]].
  cbn [Nat.add] in hwfbrctx.
  assert (epctx : (predctx)@[u]
                = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
    by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
  set (ptm' := case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]) p@[u]).
  assert (eptm : ptm@[u] = ptm').
  { rw /ptm /ptm' subst_instance_case_motive epctx //. }
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl p@[u]
                  (map_branch (subst_instance u) id br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (subst_instance u) (subst_instance u) cbty).
  { rw /cbty' /cbty /ptm' -epctx.
    exact (subst_instance_case_branch_type (Σ := Σ) u ci mdecl idecl p predctx br 0 cdecl). }
  assert (egoal3 : (case_type predctx p indices c)@[u]
                 = case_type (case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
                     p@[u] (List.map (subst_instance u) indices) c@[u]).
  { rw subst_instance_case_type epctx //. }
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rw skipn_0 /get_proj.
    exact (make_projections_case_branch_length ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c halpha). }
  assert (egoal2 : (iota_red 0 p (get_proj c) br)@[u]
                 = iota_red 0 p@[u]
                     (List.rev (make_projections ci_br c@[u]
                        (p@[u]).(pparams) (p@[u]).(pindices) (p@[u]).(puinst) (p@[u]).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (map_branch (subst_instance u) id br)).
  { rw iota_red_subst_instance. f_equal.
    rw /get_proj map_rev.
    rw subst_instance_make_projections_ctx.
    rw ecbty //. }
  rw [(tCase ci p c brs)@[u]]/= egoal2 egoal3.
  eapply conv_iota_irrel.
  + exact isdecl.
  + exact hindrel.
  + exact helim.
  + exact hfields.
  (* the scrutinee's type is a saturated [tInd] node, so the instance reaches
     its arguments by computation *)
  + specialize (iht _ _ cu). cbn in iht. rw map_app in iht. exact iht.
  + pose proof (is_irrelevant_su hirr cu) as hirr'.
    cbn in hirr'. rw map_app in hirr'. exact hirr'.
  + rw -epctx -subst_instance_app_ctx.
    exact (ihret _ _ cu).
  + exact (csc_su isdecl Hside cu).
  + exact (cbt_su isdecl wfp Hbrty cu).
  + rw -egoal3. exact (ihres _ _ cu).
  + exact hnthc.
  + rw nth_error_map hnthbr //.
  + rw -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    replace #|cbty.1@[u]| with #|cbty.1| by (now len).
    rw -egoal3 -subst_instance_lift -subst_instance_app_ctx.
    exact (ihconv _ _ cu).
Qed.

Lemma isLambda_up_subst_instance u (t : term) :
  isLambda_up t@[u] = isLambda_up t.
Proof using Type.
  induction t; cbn; auto.
Qed.

(** The decidable checks of a fixed point travel with the instance. *)
Lemma wf_fixpoint_ui {Σ0 : global_env} {mfix u} :
  wf_fixpoint Σ0 mfix -> wf_fixpoint Σ0 mfix@[u].
Proof using Type.
  intro h. red. rw -h. unfold wf_fixpoint, wf_fixpoint_gen.
  cbn. f_equal.
  { rw forallb_map. apply forallb_ext.
    intro d. cbn. apply isLambda_up_subst_instance. }
  rw map_map_compose. now rw subst_instance_check_one_fix.
Qed.

Lemma wf_cofixpoint_ui {Σ0 : global_env} {mfix u} :
  wf_cofixpoint Σ0 mfix -> wf_cofixpoint Σ0 mfix@[u].
Proof using Type.
  intro h. red. rw -h. unfold wf_cofixpoint, wf_cofixpoint_gen.
  cbn. rw map_map_compose. now rw subst_instance_check_one_cofix.
Qed.

(** The fixpoint and cofixpoint cases of [typing_convSpec0_subst_instance]
    differ only in the rule, the guard lemma and the [wf_*fixpoint_ui] lemma,
    which are the arguments of these scripts. *)
Ltac su_fix_types cu hty :=
  apply All_map; eapply All_impl; [exact hty|];
  intros d Hd; unfold on_def_type in *;
  (* a definition records the sort of its type, so the judgement
     [on_def_type] reads carries it *)
  exact (lt_su (j := TypUnivRel d.(dtype) d.(dsort)
                      d.(dname).(binder_relevance)) Hd cu).

Ltac su_fix_bodies cu hbod :=
  apply All_map; eapply All_impl; [exact hbod|];
  intros d Hd; unfold on_def_body in *;
  pose proof (lt_su Hd cu) as h;
  cbn [j_term j_typ j_univ j_rel option_map] in h;
  rw subst_instance_app_ctx fix_context_subst_instance in h;
  rw subst_instance_lift fix_context_length in h;
  rw fix_context_length length_map; exact h.

Ltac su_fix_typing rule guard_su wf_su :=
  intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix u univs cu;
  cbn; eapply meta_conv; [eapply rule;
    [ exact (wfl_su wfΓ cu)
    | eapply guard_su; tea
    | rw nth_error_map hdecl //
    | apply All_def_type_c_of; su_fix_types cu hmfixt
    | apply All_def_body_c_of; su_fix_bodies cu hmfixb
    | exact (wf_su _ _ _ wffix) ]
  | reflexivity ].

Ltac su_fix_conv rule guard_su wf_su :=
  intros Γ  mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
    wf1 wf2 hmf u univs cu;
  cbn; change ((dtype decl)@[u])
    with (dtype (map_def_su (subst_instance u) (subst_instance u)
                   (subst_instance u) decl));
  eapply rule;
  [ rw nth_error_map hnth //
  | exact (wfl_su wfΓ cu)
  | eapply guard_su; tea
  | eapply guard_su; tea
  | su_fix_types cu hty1
  | su_fix_bodies cu hbod1
  | su_fix_types cu hty2
  | su_fix_bodies cu hbod2
  | exact (wf_su _ _ _ wf1)
  | exact (wf_su _ _ _ wf2)
  | unfold conv_mfixpoint; apply All2_map;
    eapply All2_impl; [exact hmf|];
    (* a definition RECORDS the sort its type is compared at, so nothing is
       existentially quantified here any more *)
    cbn; intros d d' [cty [cbod [[hrarg] [[hname] [hsort]]]]];
    repeat split;
    [ exact (cty.2 _ _ cu)
    | pose proof (cbod.2 _ _ cu) as h;
      rw subst_instance_app_ctx fix_context_subst_instance in h;
      rw subst_instance_lift fix_context_length in h;
      rw fix_context_length length_map; exact h
    | exact hrarg | exact hname
    | cbn; refine (eq_sort_subst_instance  _ _ u _ _ _ hsort);
      now eapply consistent_instance_valid_constraints
        with (Σ := Σ.1) (φ := Σ.2) ] ].

(* ------------------------------------------------------------------------ *)
(** ** The simultaneous induction                                            *)
(* ------------------------------------------------------------------------ *)

(** Universe substitution commutes with the type of a primitive value. *)
Lemma subst_instance_prim_type u p c :
  (prim_type p c)@[u] = prim_type (mapu_prim (subst_instance_universe u) (subst_instance u) p) c.
Proof.
  destruct p as [? []]; try reflexivity.
  rw !prim_type_equation_4. cbn [subst_instance subst_instance_constr].
  now rw !subst_instance_univ_super.

Qed.

Lemma typing_convSpec0_subst_instance :
  (forall Γ t A, Σ ⨾ Γ ⊢ t : A -> su_typing_pred Γ t A)
  × (forall Γ  t u A, @convSpec0 cf gc typing Σ Γ  t u A -> su_conv_pred Γ  t u A).
Proof using All.
  apply (typing_convSpec0_ind Σ su_typing_pred su_conv_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ isdecl u univs cu.
    rw [(tRel n)@[u]]/= subst_instance_lift.
    change (decl_type decl)@[u]
      with (decl_type (map_decl_su (subst_instance u) (subst_instance u) decl)).
    econstructor.
    + exact (wfl_su wfΓ cu).
    + rw /subst_instance /= /subst_instance_context /map_context_su nth_error_map
         isdecl //.

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs u univs cu.
    cbn. rw subst_instance_univ_super.
    econstructor.
    + exact (wfl_su wfΓ cu).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB u univs cu.
    cbn. rw product_subst_instance. econstructor.
    + exact (lt_su (j := j_vass_s na A s1) X cu).
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.

  (* T4. type_Lambda.  The node records the codomain and its sort, so the rule
     sorts the codomain and this case transports that premise too. *)
  - intros Γ na A t B s1 s2 X hB ihB ht iht u univs cu.
    cbn. econstructor.
    + exact (lt_su (j := j_vass_s na A s1) X cu).
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.
    + specialize (iht _ _ cu). now rw subst_instance_cons in iht.

  (* T5. type_LetIn, whose conclusion is the ZETA REDUCT of the let's type *)
  - intros Γ na b B t A s sA X hA ihA ht iht u univs cu.
    cbn. rw subst_instance_subst. cbn. econstructor.
    + exact (lt_su (j := Judge (Some b) B (Some s) (Some na.(binder_relevance)))
               X cu).
    + specialize (ihA _ _ cu). now rw subst_instance_cons in ihA.
    + specialize (iht _ _ cu). now rw subst_instance_cons in iht.

  (* T6. type_App, which carries the binder's judgement and the codomain's
     sorting in place of the product's *)
  - intros Γ t na A B sA sB v X hB ihB ht iht hv ihv u univs cu.
    cbn. rw subst_instance_subst. cbn. eapply type_App.
    + exact (lt_su (j := j_vass_s na A sA) X cu).
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.
    + exact (iht _ _ cu).
    + exact (ihv _ _ cu).

  (* T7. type_Const *)
  - intros Γ cst ui decl wfΓ isdecl hcons u univs cu.
    cbn. rw subst_instance_two. econstructor.
    + exact (wfl_su wfΓ cu).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.

  (* T8. type_Ind.  The node is SATURATED, so the rule walks its arguments along
     the declared telescope and concludes at the inductive's own sort. *)
  - intros Γ ind ui args mdecl idecl wfΓ isdecl hcons ind_inst u univs cu.
    cbn. rw subst_instance_univ_two. econstructor.
    + exact (wfl_su wfΓ cu).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + pose proof (c := ctx_inst_su ind_inst cu).
      rw -rev_subst_instance subst_instance_ind_telescope in c. exact c.

  (* T9. type_Construct, whose type is the declared conclusion under the
     substitution its arguments make: [cstr_node_type], not
     [type_of_constructor] with an arities substitution. *)
  - intros Γ ind i ui args mdecl idecl cdecl wfΓ isdecl hcons ind_inst u univs cu.
    rw subst_instance_cstr_node_type [(tConstruct ind i ui args)@[u]]/=.
    econstructor.
    + exact (wfl_su wfΓ cu).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + pose proof (c := ctx_inst_su ind_inst cu).
      rw -rev_subst_instance subst_instance_cstr_telescope in c. exact c.

  (* T10. type_Case.  The node's type is [case_type], the motive applied along
     the spine the predicate context presents, and the scrutinee's type is a
     saturated [tInd] node. *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty Hres IHres u univs cu.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst
                        iscof no_projs indices_eq sort_eq].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    rw subst_instance_case_type epctx [(tCase ci p c brs)@[u]]/=.
    eapply type_Case.
    + exact isdecl.
    + rw -epctx -subst_instance_app_ctx. exact (IHpret _ _ cu).
    + specialize (IHc _ _ cu). cbn in IHc. rw map_app in IHc. exact IHc.
    + apply case_side_conditions_c_of; exact (csc_su isdecl Hside cu).
    + apply case_branch_typing_c_of; exact (cbt_su isdecl wfp Hbrty cu).
    + specialize (IHres _ _ cu). rw subst_instance_case_type epctx in IHres.
      exact IHres.

  (* T11. type_Proj *)
  - intros Γ pr c ui mdecl idecl cdecl pdecl args sp isdecl hcons hc ihc e
      pars_inst hs ihs hcompat u univs cu.
    (* the conclusion type moves by the same two rewrites as the rule's sort
       premise, which is that type *)
    specialize (ihs _ _ cu). cbn in ihs.
    rw subst_instance_subst in ihs. cbn in ihs.
    rw subst_instance_rev subst_instance_two in ihs.
    cbn. rw subst_instance_subst. cbn. rw subst_instance_rev.
    rw subst_instance_two.
    econstructor.
    + exact isdecl.
    (* the recorded instance stays declared under the substitution, as at T8 *)
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    (* the scrutinee's type is a saturated [tInd] node *)
    + specialize (ihc _ _ cu). cbn in ihc. exact ihc.
    + rw length_map. assumption.
    (* the parameters the node records get a walk of their own *)
    + pose proof (cpars := ctx_inst_su pars_inst cu).
      rw -rev_subst_instance subst_instance_two_context in cpars. exact cpars.
    + exact ihs.
    + rw -subst_instance_univ_two.
      eapply eq_sort_subst_instance; [|exact hcompat].
      exact (consistent_instance_valid_constraints Σ.1 Σ.2 u univs wfΣ cu).

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix hobs u univs cu.
    cbn. eapply meta_conv.
    + eapply type_Fix.
      * exact (wfl_su wfΓ cu).
      * eapply fix_guard_subst_instance; tea.
      * rw nth_error_map hdecl //.
      * apply All_def_type_c_of, All_map. eapply All_impl; [exact hmfixt|].
        intros d Hd. unfold on_def_type in *.
        (* a definition records the sort of its type, so the judgement
           [on_def_type] reads carries it *)
        exact (lt_su (j := TypUnivRel d.(dtype) d.(dsort)
                             d.(dname).(binder_relevance)) Hd cu).
      * apply All_def_body_c_of, All_map. eapply All_impl; [exact hmfixb|].
        intros d Hd. unfold on_def_body in *.
        pose proof (lt_su Hd cu) as h.
        cbn [j_term j_typ j_univ j_rel option_map] in h.
        rw subst_instance_app_ctx fix_context_subst_instance in h.
        rw subst_instance_lift fix_context_length in h.
        rw fix_context_length length_map. exact h.
      * red. rw -wffix. unfold wf_fixpoint, wf_fixpoint_gen.
        f_equal.
        { rw forallb_map. solve_all. cbn. apply isLambda_up_subst_instance. }
        rw map_map_compose. now rw subst_instance_check_one_fix.
      * eapply (fix_obligations_All_si Σ Γ mfix u univs guard hobs); [|obligations_typed].
        intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_si ob_pi_si ob_pi_sort_si. exact (ih _ _ cu, ihs _ _ cu).
    + reflexivity.

  (* T13. type_CoFix *)
  - su_fix_typing type_CoFix cofix_guard_subst_instance @wf_cofixpoint_ui.

  (* T13b. type_Prim *)
  - intros Γ p prim_ty cdecl wfΓ hprim hdecl hinv hp u univs cu.
    cbn. rw subst_instance_prim_type. eapply type_Prim.
    + exact (wfl_su wfΓ cu).
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + destruct hp as [i|f|s|a wfl [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      * eapply (wf_universe_subst_instance Σ); tea. exact wfΣ1.
      * exact (ihty _ _ cu).
      * exact (ihdef _ _ cu).
      * cbn. apply All_map. eapply All_impl; [exact hvals|].
        intros x [_ ih]. exact (ih _ _ cu).

  (* T14. type_Conv *)
  - intros Γ t A B s ht iht hB ihB cum icum u univs cu.
    eapply type_Conv.
    + exact (iht _ _ cu).
    + exact (ihB _ _ cu).
    + exact (icum _ _ cu).

  (* T15-T17. the lift rules *)
  - intros Γ A s s' hA ihA hws hle u univs cu.
    specialize (ihA _ _ cu). cbn in *. eapply type_Up; [exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ t A s s' ht iht hA ihA hws hle u univs cu.
    specialize (iht _ _ cu). specialize (ihA _ _ cu). cbn in *.
    eapply type_Raise; [exact iht|exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ t A s s' ht iht hA ihA hws hle u univs cu.
    specialize (iht _ _ cu). specialize (ihA _ _ cu). cbn in *.
    eapply type_Lower; [exact iht|exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ na sA sB A B s s' sT sU g wfΓ hg ihg hT ihT hc hrel hws hle hU ihU u univs cu.
    specialize (ihg _ _ cu). specialize (ihT _ _ cu). specialize (ihU _ _ cu).
    rw subst_instance_arity_up in ihU. rw subst_instance_arity_up.
    refine (type_UpA _ _ na (subst_instance_sort u sA) (subst_instance_sort u sB)
              (subst_instance u A) (subst_instance u B) (subst_instance_sort u s)
              (subst_instance_sort u s') _ _ (subst_instance u g) ihg ihT _ _ _ _ ihU).
    1: exact (subst_instance_arity_concl u B s hc).
    1: { change (is_true (arity_relevant (subst_instance u (tProd na sA sB A B)))).
         now rw subst_instance_arity_relevant. }
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].

  (* ---------------------------------------------------------------- *)
  (* T18. type_Nat: only the local context is universe-instantiated. *)
  - intros Γ key value md view wfΓ found u univs cu.
    cbn. eapply type_Nat with (view := view);[exact (wfl_su wfΓ cu)|exact found].

  (* T19. type_Str: an instance acts on the annotations of the expansion and
     leaves its shape and its type unchanged. *)
  - intros Γ n p e wfΓ he ihe hg hea u univs cu.
    rw string_type_instance. cbn [subst_instance subst_instance_constr].
    pose proof (ihe _ _ cu) as h'. rw string_type_instance in h'.
    eapply type_Str;[exact h'|exact hg|].
    exact (string_shape_instance u n p e (proj1 (andb_prop _ _ hg)) hea).

  (* C1. conv_Trans *)
  - intros Γ  t v w A hclΓ c1 ic1 c2 ic2 u univs cu.
    eapply conv_Trans.
    + rw on_free_vars_ctx_subst_instance. exact hclΓ.
    + exact (ic1 _ _ cu).
    + exact (ic2 _ _ cu).

  (* C2. conv_Sym *)
  - intros Γ  t v A c ic u univs cu.
    eapply conv_Sym. exact (ic _ _ cu).

  (* C3. conv_Refl *)
  - intros Γ  t A ht iht u univs cu.
    eapply conv_Refl. exact (iht _ _ cu).

  (* C4. conv_Conv *)
  - intros Γ  t v A B s c1 ic1 hB ihB c2 ic2 u univs cu.
    eapply conv_Conv.
    + exact (ic1 _ _ cu).
    + exact (ihB _ _ cu).
    + exact (ic2 _ _ cu).

  (* C5. conv_Ind.  The node is saturated, so the congruence compares the two
     argument lists along the declared telescope and concludes at the
     inductive's own sort, which is where the two instances compose. *)
  - intros Γ  i ui ui' args args' mdecl idecl wfΓ hdecl cup cup' hcmp hargs
      u univs cu.
    cbn. rw subst_instance_univ_two. eapply conv_Ind.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hcmp].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + pose proof (c := conv_ctx_inst_su hargs cu).
      rw -rev_subst_instance subst_instance_ind_telescope in c. exact c.

  (* C6. conv_Construct.  Same, and the conclusion type is the declared
     conclusion under the LEFT arguments' substitution, which is
     [subst_instance_cstr_node_type]. *)
  - intros Γ  i k ui ui' args args' mdecl idecl cdecl wfΓ hdecl cup cup' hcmp
      hargs u univs cu.
    rw subst_instance_cstr_node_type [(tConstruct i k ui args)@[u]]/=
       [(tConstruct i k ui' args')@[u]]/=.
    eapply conv_Construct.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hcmp].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + pose proof (c := conv_ctx_inst_su hargs cu).
      rw -rev_subst_instance subst_instance_cstr_telescope in c. exact c.

  (* C7. conv_Sort *)
  - intros Γ  s s' wfΓ hs hs' hcmp u univs cu.
    cbn. rw subst_instance_univ_super. eapply conv_Sort.
    + exact (wfl_su wfΓ cu).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + refine (eq_sort_subst_instance  _ _ u _ _ _ hcmp).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* C8. conv_Const *)
  - intros Γ  c decl ui ui' wfΓ hdecl cup cup' hcmp u univs cu.
    cbn. rw subst_instance_two. eapply conv_Const.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hcmp].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* C9. conv_App.  The rule carries the binder's judgement and the two
     conversions the product is built from, in place of the product's typing. *)
  - intros Γ  na na' t t' v v' A A' B B' sA sA' sB sB' eqna esA wsA esB wsB X
      cA icA cB icB ct ict cv icv u univs cu.
    cbn. rw subst_instance_subst. cbn. eapply conv_App.
    + exact eqna.
    + refine (eq_sort_subst_instance  _ _ u _ _ _ esA).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + refine (eq_sort_subst_instance  _ _ u _ _ _ esB).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + exact (lt_su (j := j_vass_s na A sA) X cu).
    + exact (icA _ _ cu).
    + specialize (icB _ _ cu). now rw subst_instance_cons in icB.
    + exact (ict _ _ cu).
    + exact (icv _ _ cu).

  (* C10. conv_Lambda *)
  - intros Γ  na na' ty ty' codom codom' s s' s2 s2' t t' eqna es ws es2 ws2 X
           c1 ic1 hcod ihcod c2 ic2 u univs cu.
    cbn. eapply conv_Lambda;
      [exact eqna| | | | | |exact (ic1 _ _ cu)| |].
    1:{ refine (eq_sort_subst_instance  _ _ u _ _ _ es).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2). }
    1:{ eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1. }
    1:{ refine (eq_sort_subst_instance  _ _ u _ _ _ es2).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2). }
    1:{ eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1. }
    + exact (lt_su (j := j_vass_s na ty s) X cu).
    + specialize (ihcod _ _ cu). now rw subst_instance_cons in ihcod.
    + specialize (ic2 _ _ cu). now rw subst_instance_cons in ic2.

  (* C11. conv_Prod *)
  - intros Γ  na na' a a' b b' s1 s1' s2 s2' eqna es1 ws1 es2 ws2 X c1 ic1 c2 ic2 u univs cu.
    cbn. rw product_subst_instance. eapply conv_Prod;
      [exact eqna| | | | | |exact (ic1 _ _ cu)|].
    1:{ refine (eq_sort_subst_instance  _ _ u _ _ _ es1).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2). }
    1:{ eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1. }
    1:{ refine (eq_sort_subst_instance  _ _ u _ _ _ es2).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2). }
    1:{ eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1. }
    + exact (lt_su (j := j_vass_s na a s1) X cu).
    + specialize (ic2 _ _ cu). now rw subst_instance_cons in ic2.

  (* C12. conv_LetIn *)
  - intros Γ  na na' t t' ty ty' codom codom' s s' s2 v v' eqna es ws X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 u univs cu.
    (* the conclusion is the let's ZETA REDUCT, as at [type_LetIn] *)
    rw subst_instance_subst. cbn. eapply conv_LetIn;
      [exact eqna| | | |exact (ic1 _ _ cu)|exact (ic2 _ _ cu)| |].
    1:{ refine (eq_sort_subst_instance  _ _ u _ _ _ es).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2). }
    1:{ eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1. }
    + exact (lt_su (j := Judge (Some t) ty (Some s) (Some na.(binder_relevance))) X cu).
    + specialize (ihcod _ _ cu). now rw subst_instance_cons in ihcod.
    + specialize (ic3 _ _ cu). now rw subst_instance_cons in ic3.

  (* C13. conv_Case *)
  - intros Γ  ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' isdecl hsort
      hret ihret Hside Hbrty hres ihres hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs hright ihrigh u univs cu.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst
                        iscof no_projs indices_eq sort_eq].
    pose proof Hside' as Hside0'.
    destruct Hside0'
      as [eq_npars2 wfp2 cup2 wfpctx2 conv_pctx2 isallowed2 Her2 ind_inst2 iscof2
          no_projs2 indices_eq2 sort_eq2].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    unfold ptm' in *. unfold predctx' in *. clear ptm' predctx'.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    (* the same at the MIRROR predicate [p'] *)
    set (predctx2 := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
    assert (epctx2 : predctx2@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p'@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p' u).
    rw subst_instance_case_type epctx [(tCase ci p c brs)@[u]]/=
       [(tCase ci p' c' brs')@[u]]/=.
    eapply conv_Case.
    + exact isdecl.
    + refine (eq_sort_subst_instance  _ _ u _ _ _ hsort).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + rw -epctx -subst_instance_app_ctx. exact (ihret _ _ cu).
    + exact (csc_su isdecl Hside cu).
    + exact (cbt_su isdecl wfp Hbrty cu).
    + specialize (ihres _ _ cu). rw subst_instance_case_type epctx in ihres.
      exact ihres.
    + rw -epctx2 -subst_instance_app_ctx. exact (ihret' _ _ cu).
    + exact (csc_su isdecl Hside' cu).
    + exact (cbt_su isdecl wfp2 Hbrty' cu).
    + (* conv_predicate *)
      destruct hp as [hpars3 [[huniv] [hpctxeq hpret]]].
      refine (_, (_, (hpctxeq, _))).
      * cbn. rw -!map_app.
        pose proof (cpars := conv_ctx_inst_su hpars3 cu).
        rw -rev_subst_instance subst_instance_ind_telescope in cpars.
        exact cpars.
      * constructor. apply precompose_subst_instance.
        eapply cmp_universe_instance_impl; [|exact huniv].
        apply eq_universe_subst_instance.
        now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
      * specialize (hpret.2 _ _ cu) as h.
        rw subst_instance_app_ctx inst_case_predicate_context_subst_instance in h.
        exact h.
    + specialize (ihcc _ _ cu). cbn in ihcc. rw map_app in ihcc. exact ihcc.
    + (* conv_branches *)
      unfold conv_branches, conv_branch in *.
      apply (All3_map_all _ brs brs' typs (map_branch (subst_instance u) id)
               (map_branch (subst_instance u) id) (subst_instance u)).
      eapply All3_impl; [exact hbrs|].
      cbn. intros br br' ty [eqb hbod].
      split; [exact eqb|].
      specialize (hbod.2 _ _ cu) as h.
      rw subst_instance_app_ctx inst_case_branch_context_subst_instance in h.
      exact h.
    + specialize (ihrigh _ _ cu). cbn in ihrigh.
      rw subst_instance_case_type epctx in ihrigh. exact ihrigh.

  (* C14. conv_Proj *)
  - intros Γ  pr c c' ui ui' mdecl idecl cdecl pdecl args args' sp sp' isdecl
      esp wsp eui hcons hcons' hlen hps ihps hpars cc icc hcompat u univs cu.
    specialize (ihps _ _ cu). cbn in ihps.
    rw subst_instance_subst in ihps. cbn in ihps.
    rw subst_instance_rev subst_instance_two in ihps.
    cbn. rw subst_instance_subst. cbn.
    rw subst_instance_rev subst_instance_two.
    eapply conv_Proj; tea.
    + refine (eq_sort_subst_instance  _ _ u _ _ _ esp).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + (* the two instances the two nodes record, compared after the
         substitution, exactly as [conv_Ind] compares its own two *)
      apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact eui].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.
    + rw length_map. assumption.
    (* the parameters the node records are compared along the declared ones *)
    + pose proof (cpars := conv_ctx_inst_su hpars cu).
      rw -rev_subst_instance subst_instance_two_context in cpars. exact cpars.
    + (* the scrutinee's type is a saturated [tInd] node *)
      specialize (icc _ _ cu). now cbn in icc.
    + rw -subst_instance_univ_two.
      eapply eq_sort_subst_instance; [|exact hcompat].
      exact (consistent_instance_valid_constraints Σ.1 Σ.2 u univs wfΣ cu).

  (* C15. conv_Fix *)
  - intros Γ  mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf hob1 hob2 u univs cu.
    cbn. change ((dtype decl)@[u])
      with (dtype (map_def_su (subst_instance u) (subst_instance u)
                     (subst_instance u) decl)).
    eapply conv_Fix.
    + rw nth_error_map hnth //.
    + exact (wfl_su wfΓ cu).
    + eapply fix_guard_subst_instance; tea.
    + eapply fix_guard_subst_instance; tea.
    + apply All_map. eapply All_impl; [exact hty1|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_su (j := TypUnivRel d.(dtype) d.(dsort)
                           d.(dname).(binder_relevance)) Hd cu).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros d Hd. unfold on_def_body in *.
      pose proof (lt_su Hd cu) as h.
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rw subst_instance_app_ctx fix_context_subst_instance in h.
      rw subst_instance_lift fix_context_length in h.
      rw fix_context_length length_map. exact h.
    + apply All_map. eapply All_impl; [exact hty2|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_su (j := TypUnivRel d.(dtype) d.(dsort)
                           d.(dname).(binder_relevance)) Hd cu).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros d Hd. unfold on_def_body in *.
      pose proof (lt_su Hd cu) as h.
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rw subst_instance_app_ctx fix_context_subst_instance in h.
      rw subst_instance_lift fix_context_length in h.
      rw fix_context_length length_map. exact h.
    + red. rw -wf1. unfold wf_fixpoint, wf_fixpoint_gen.
      f_equal.
      { rw forallb_map. solve_all. cbn. apply isLambda_up_subst_instance. }
      rw map_map_compose. now rw subst_instance_check_one_fix.
    + red. rw -wf2. unfold wf_fixpoint, wf_fixpoint_gen.
      f_equal.
      { rw forallb_map. solve_all. cbn. apply isLambda_up_subst_instance. }
      rw map_map_compose. now rw subst_instance_check_one_fix.
    + unfold conv_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      (* a definition RECORDS the sort its type is compared at, so nothing is
         existentially quantified here any more *)
      cbn. intros d d' [cty [cbod [[hrarg] [[hname] [hsort]]]]].
      repeat split.
      * exact (cty.2 _ _ cu).
      * specialize (cbod.2 _ _ cu) as h.
        rw subst_instance_app_ctx fix_context_subst_instance in h.
        rw subst_instance_lift fix_context_length in h.
        rw fix_context_length length_map. exact h.
      * exact hrarg.
      * exact hname.
      * cbn. refine (eq_sort_subst_instance  _ _ u _ _ _ hsort).
        now eapply consistent_instance_valid_constraints
          with (Σ := Σ.1) (φ := Σ.2).
    + eapply (fix_obligations_All_si Σ Γ mfix u univs g1 hob1); [|obligations_typed].
      intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_si ob_pi_si ob_pi_sort_si. exact (ih _ _ cu, ihs _ _ cu).
    + eapply (fix_obligations_All_si Σ Γ mfix' u univs g2 hob2); [|obligations_typed].
      intros ob [[_ ih] [_ ihs]]. cbv beta delta [on_obligation]. rw ob_lambda_si ob_pi_si ob_pi_sort_si. exact (ih _ _ cu, ihs _ _ cu).

  (* C16. conv_CoFix *)
  - su_fix_conv conv_CoFix cofix_guard_subst_instance @wf_cofixpoint_ui.

  (* C16b. conv_Prim *)
  - intros Γ  p p' prim_ty cdecl wfΓ hprim hdecl hinv hp hp' hps u univs cu.
    assert (hyps : forall q, primitive_typing_hyps (fun _ => su_conj) Σ Γ q ->
                             primitive_typing_hyps typing (Σ.1, univs) Γ@[u]
                               (mapu_prim (subst_instance_universe u) (subst_instance u) q)).
    { intros q [i|f|s|a wfl [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      + eapply (wf_universe_subst_instance Σ); tea. exact wfΣ1.
      + exact (ihty _ _ cu).
      + exact (ihdef _ _ cu).
      + cbn. apply All_map. eapply All_impl; [exact hvals|].
        intros x [_ ih]. exact (ih _ _ cu). }
    cbn. rw subst_instance_prim_type. eapply conv_Prim.
    + exact (wfl_su wfΓ cu).
    + now rw prim_val_tag_map.
    + exact hdecl.
    + now rw prim_val_tag_map.
    + exact (hyps _ hp).
    + exact (hyps _ hp').
    + destruct hps as [i|fl|st|a a' hu [_ ihty] [_ ihdef] hvals].
      1-3: constructor.
      constructor.
      * eapply eq_universe_subst_instance; [|exact hu].
        now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
      * exact (ihty _ _ cu).
      * exact (ihdef _ _ cu).
      * cbn. apply All2_map. eapply All2_impl; [exact hvals|].
        intros x y [_ ih]. exact (ih _ _ cu).

  (* C17. conv_beta *)
  - intros Γ  na A t a B sA sB na' A' B' sA' sB' X hB ihB ht iht ha iha hl ihl u univs cu.
    cbn. rw !subst_instance_subst. cbn. eapply conv_beta.
    + exact (lt_su (j := j_vass_s na A sA) X cu).
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.
    + specialize (iht _ _ cu). now rw subst_instance_cons in iht.
    + exact (iha _ _ cu).
    + exact (ihl _ _ cu).

  (* C18. conv_zeta *)
  - intros Γ  na A t a B sA sB X ht iht hB ihB u univs cu.
    cbn. rw !subst_instance_subst. cbn. eapply conv_zeta.
    + exact (lt_su (j := Judge (Some a) A (Some sA)
                        (Some na.(binder_relevance))) X cu).
    + specialize (iht _ _ cu). now rw subst_instance_cons in iht.
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.

  (* C19. conv_rel *)
  - intros Γ  i body decl wfΓ hnth hbody u univs cu.
    cbn. rw !subst_instance_lift.
    eapply (conv_rel _ _ _  i body@[u]
              (map_decl_su (subst_instance u) (subst_instance u) decl)).
    + exact (wfl_su wfΓ cu).
    + rw /subst_instance /= /subst_instance_context /map_context_su nth_error_map
         hnth //.
    + cbn. rw hbody //.

  (* C20. conv_iota_rel *)
  - intros Γ  ci mdecl idecl cdecl cnum ui args p ps brs br indices predctx ptm
      isdecl hui hindrel ht iht hrel hnthc args_inst hnodety hret ihret Hside Hbrty
      hres ihres hnth hlen u univs cu.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst
                        iscof no_projs indices_eq sort_eq].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    rw subst_instance_case_type epctx
       [(tCase ci p (tConstruct ci cnum ui args) brs)@[u]]/=
       iota_red_subst_instance.
    eapply conv_iota_rel.
    + exact isdecl.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hui].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
    + exact hindrel.
    (* the scrutinee is a constructor NODE and its type a saturated [tInd] *)
    + specialize (iht _ _ cu). cbn in iht. rw map_app in iht. exact iht.
    + pose proof (is_relevant_su hrel cu) as hr'.
      cbn in hr'. rw map_app in hr'. exact hr'.
    + exact hnthc.
    (* the walk over the constructor's arguments, at the predicate's instance *)
    + pose proof (cargs := ctx_inst_su args_inst cu).
      rw -rev_subst_instance subst_instance_cstr_telescope in cargs. exact cargs.
    (* and the equation that pins the parameters and the indices *)
    (* [/=] will not unfold [subst_instance] at the [tInd] the equation
       produces, since it is a class projection, so name the two constants. *)
    + rw -subst_instance_cstr_node_type hnodety.
      cbn [subst_instance subst_instance_constr]. rw ?map_app //.
    + rw -epctx -subst_instance_app_ctx. exact (ihret _ _ cu).
    + exact (csc_su isdecl Hside cu).
    + exact (cbt_su isdecl wfp Hbrty cu).
    + specialize (ihres _ _ cu). rw subst_instance_case_type epctx in ihres.
      exact ihres.
    + rw nth_error_map hnth //.
    + cbn. now len.

  (* C21. conv_iota_irrel *)
  - exact conv_iota_irrel_subst_instance.

  (* C22. conv_fix *)
  - intros Γ  mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel u univs cu.
    unfold unfold_fix in hunf.
    destruct (nth_error mfix idx) as [d|] eqn:E; [|discriminate].
    noconf hunf.
    cbn [subst_instance subst_instance_constr].
    rw !subst_instance_mkApps. cbn [subst_instance subst_instance_constr].
    eapply conv_fix.
    + specialize (iht _ _ cu). now rw subst_instance_mkApps in iht.
    + unfold unfold_fix. rw nth_error_map E.
      cbn [option_map map_def_su rarg dbody].
      now rw subst_instance_subst fix_subst_instance_subst.
    (* [is_constructor] looks at the spine's ARGUMENTS, which the annotation's
       own map moves *)
    + unfold is_constructor in *.
      rw !map_map_compose.
      destruct (nth_error args (rarg d)) eqn:E2; [|discriminate].
      rw nth_error_map E2 in hcstr |- *. cbn [option_map] in hcstr |- *.
      rw nth_error_map E2 /=.
      change (aa_arg a@[u]) with ((aa_arg a)@[u]).
      now rw isConstruct_app_subst_instance.
    + rw nth_error_map hnth //.
    + cbn. exact (iharg _ _ cu).
    + exact (is_relevant_su hrel cu).

  (* C23. conv_cofix_proj *)
  (* the projected node carries its own instance, parameters and sort, so name
     them apart from the instance [u] being substituted *)
  - intros Γ  pr pu ppars psp mfix idx args narg fn T ht iht hred ihred hunf
      u univs cu.
    unfold unfold_cofix in hunf.
    destruct (nth_error mfix idx) as [d|] eqn:E; [|discriminate].
    noconf hunf.
    cbn [subst_instance subst_instance_constr].
    rw !subst_instance_mkApps. cbn [subst_instance subst_instance_constr].
    eapply conv_cofix_proj.
    + specialize (iht _ _ cu).
      cbn [subst_instance subst_instance_constr] in iht.
      rw subst_instance_mkApps in iht.
      cbn [subst_instance subst_instance_constr] in iht. exact iht.
    + specialize (ihred _ _ cu).
      cbn [subst_instance subst_instance_constr] in ihred.
      rw subst_instance_mkApps in ihred.
      cbn [subst_instance subst_instance_constr] in ihred. exact ihred.
    + unfold unfold_cofix. rw nth_error_map E.
      cbn [option_map map_def_su rarg dbody].
      now rw subst_instance_subst cofix_subst_instance_subst.

  (* C24. conv_delta *)
  - intros Γ  c decl body isdecl ui ht iht hbody u univs cu.
    cbn. rw !subst_instance_two. eapply conv_delta; tea.
    + specialize (iht _ _ cu). cbn in iht. now rw subst_instance_two in iht.

  (* C25. conv_proj.  The projection node records the instance, the parameters
     and the field's sort, and the scrutinee is a constructor NODE, so the
     rule's walk and its equation move with the instance. *)
  - intros Γ  pr ui pars sp mdecl idecl cdecl pdecl args ui' arg T ht iht harg iharg hnth
      isdecl args_inst hnodety u univs cu.
    cbn. eapply conv_proj.
    + specialize (iht _ _ cu). now cbn in iht.
    + specialize (iharg _ _ cu). now cbn in iharg.
    + rw nth_error_map hnth //.
    + exact isdecl.
    + pose proof (cargs := ctx_inst_su args_inst cu).
      rw -rev_subst_instance subst_instance_cstr_telescope in cargs. exact cargs.
    + rw -subst_instance_cstr_node_type hnodety.
      cbn [subst_instance subst_instance_constr]. rw //.

  (* C26. conv_quot_lift.  Both sides are typed as wholes; the reduct's head
     is the argument of a node of the redex, which the instance moves with the
     node. *)
  - intros Γ  lift ui decl mk ui' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      hlift hkind hmk hmkkind hnode hfa hm3 hq ihq hrel ht iht hu ihu u univs cu.
    rw !subst_instance_mkApps. cbn [map subst_instance subst_instance_constr].
    (* the reduct's head is the instance of the node's argument, which is the
       argument of the instance of the node *)
    change (subst_instance u (aa_arg n4)) with (aa_arg (subst_instance u n4)).
    eapply conv_quot_lift with (m3 := subst_instance u m3);
      [exact hlift|exact hkind|exact hmk|exact hmkkind| | | | | | |].
    + etransitivity; [exact (f_equal (subst_instance u) hnode)|].
      rw subst_instance_mkApps. cbn [map subst_instance subst_instance_constr].
      reflexivity.
    + etransitivity; [exact (f_equal (subst_instance u) hfa)|reflexivity].
    + cbn. revert hm3. clear. destruct (aa_scod m3); exact id.
    + cbn. exact (ihq _ _ cu).
    + exact (is_relevant_su hrel cu).
    + specialize (iht _ _ cu). now rw subst_instance_mkApps in iht.
    + specialize (ihu _ _ cu). now rw subst_instance_mkApps in ihu.

  (* C27. conv_quot_ind *)
  - intros Γ  ind ui decl mk ui' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      hind hkind hmk hmkkind hnode hfa hq ihq hrel ht iht hu ihu u univs cu.
    rw !subst_instance_mkApps. cbn [map subst_instance subst_instance_constr].
    (* the reduct's head is the instance of the node's argument, which is the
       argument of the instance of the node *)
    change (subst_instance u (aa_arg n4)) with (aa_arg (subst_instance u n4)).
    eapply conv_quot_ind;
      [exact hind|exact hkind|exact hmk|exact hmkkind| | | | | |].
    + etransitivity; [exact (f_equal (subst_instance u) hnode)|].
      rw subst_instance_mkApps. cbn [map subst_instance subst_instance_constr].
      reflexivity.
    + etransitivity; [exact (f_equal (subst_instance u) hfa)|reflexivity].
    + cbn. exact (ihq _ _ cu).
    + exact (is_relevant_su hrel cu).
    + specialize (iht _ _ cu). now rw subst_instance_mkApps in iht.
    + specialize (ihu _ _ cu). now rw subst_instance_mkApps in ihu.

  (* C28. conv_PI *)
  - intros Γ  t v A ht iht hu ihu hirr u univs cu.
    eapply conv_PI.
    + exact (iht _ _ cu).
    + exact (ihu _ _ cu).
    + exact (is_irrelevant_su hirr cu).

  (* C29. conv_η_fun, whose product carries the codomain's sort, so the rule
     sorts the codomain as well *)
  - intros Γ  na t v A B sA sB X hB ihB ht iht hu ihu c ic u univs cu.
    cbn. eapply conv_η_fun.
    + exact (lt_su (j := j_vass_s na A sA) X cu).
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.
    + exact (iht _ _ cu).
    + exact (ihu _ _ cu).
    + specialize (ic _ _ cu).
      rw subst_instance_cons in ic.
      cbn [subst_instance subst_instance_constr] in ic.
      rw !subst_instance_lift in ic. exact ic.

  (* C30. conv_η_record.  The scrutinee's type is a saturated [tInd] node and
     each expansion is a constructor NODE, which is
     [subst_instance_record_eta]. *)
  - intros Γ  t v ind mdecl idecl cdecl univ args isdecl heta ht iht hu ihu
      c ic u univs cu.
    cbn. eapply conv_η_record; tea.
    + specialize (iht _ _ cu). now cbn in iht.
    + specialize (ihu _ _ cu). now cbn in ihu.
    + specialize (ic _ _ cu).
      rw !subst_instance_record_eta in ic. now cbn in ic.

  (* C31-C36. the lift rules *)
  - intros Γ  t v A s s' c ic hA ihA hws hle u univs cu.
    specialize (ic _ _ cu). specialize (ihA _ _ cu). cbn in *.
    eapply conv_Raise; [exact ic|exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  t v A s s' c ic hA ihA hws hle u univs cu.
    specialize (ic _ _ cu). specialize (ihA _ _ cu). cbn in *.
    eapply conv_Lower; [exact ic|exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  A A' s s' t t' w1 w2 w3 w4 e1 e2 l1 l2 c ic u univs cu.
    specialize (ic _ _ cu). cbn in *.
    eapply conv_Up; [..|exact ic].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  A s s' hA ihA hws hc u univs cu.
    specialize (ihA _ _ cu). cbn in *.
    eapply conv_up_refl; [exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  A s s' s'' hA ihA w1 w2 l1 l2 u univs cu.
    specialize (ihA _ _ cu). cbn in *.
    eapply conv_up_up; [exact ihA|..].
    all: repeat first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  na A B sA sB s' X hB ihB hws hle u univs cu.
    specialize (ihB _ _ cu). rw subst_instance_cons in ihB. cbn in *.
    rw product_subst_instance. eapply conv_up_Prod.
    + exact (lt_su (j := j_vass_s na A sA) X cu).
    + exact ihB.
    + first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
    + rw -product_subst_instance. first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  na A B s1 s1' s2 X hB ihB hB' ihB' w1 w2 l u univs cu.
    specialize (ihB _ _ cu). specialize (ihB' _ _ cu).
    rw subst_instance_cons in ihB. rw subst_instance_cons in ihB'. cbn in *.
    rw !product_subst_instance. eapply conv_up_dom.
    + exact (lt_su (j := j_vass_s na A s1) X cu).
    + exact ihB.
    + exact ihB'.
    + first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
    + rw -product_subst_instance. first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
    + first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  (* C38-C40. the match return and block type lift rules *)
  - intros Γ  ci p c brs s' T hw hl ht iht hu ihu u univs cu.
    specialize (iht _ _ cu). specialize (ihu _ _ cu). cbn in iht, ihu |- *.
    change (map_predicate (subst_instance_instance u) (subst_instance_sort u) (subst_instance u) (subst_instance u) id (lift_predicate p s'))
      with (lift_predicate (map_predicate (subst_instance_instance u) (subst_instance_sort u) (subst_instance u) (subst_instance u) id p) (subst_instance_sort u s')) in iht |- *.
    eapply conv_case_up; [| |exact iht|exact ihu].
    all: first [ exact wfΣ1
          | now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)
          | refine (eq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]
          | (eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1) ].
  - intros Γ  mfix mfix' idx T ht iht hu ihu hm u univs cu.
    specialize (iht _ _ cu). specialize (ihu _ _ cu). cbn in iht, ihu |- *.
    eapply conv_fix_up; [exact iht|exact ihu|].
    unfold conv_mfixpoint_up in *. apply All2_map.
    eapply All2_impl; [exact hm|].
    cbn. intros d d' [[cty icty] [hbod [hrarg [hname hsort]]]].
    repeat split.
    * exact (icty _ _ cu).
    * rw (unbox hbod). reflexivity.
    * exact (unbox hrarg).
    * exact (unbox hname).
    * refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|exact (unbox hsort)].
  - intros Γ  mfix mfix' idx T ht iht hu ihu hm u univs cu.
    specialize (iht _ _ cu). specialize (ihu _ _ cu). cbn in iht, ihu |- *.
    eapply conv_cofix_up; [exact iht|exact ihu|].
    unfold conv_mfixpoint_up in *. apply All2_map.
    eapply All2_impl; [exact hm|].
    cbn. intros d d' [[cty icty] [hbod [hrarg [hname hsort]]]].
    repeat split.
    * exact (icty _ _ cu).
    * rw (unbox hbod). reflexivity.
    * exact (unbox hrarg).
    * exact (unbox hname).
    * refine (leq_sort_subst_instance  _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|exact (unbox hsort)].
  (* C41-C42. the arity lift *)
  - intros Γ T T' s' t' g g' sU ht iht hu ihu cT icT hs cg icg u univs cu.
    specialize (iht _ _ cu). specialize (ihu _ _ cu).
    specialize (icT _ _ cu). specialize (icg _ _ cu).
    rw subst_instance_arity_up in iht. rw subst_instance_arity_up in ihu.
    rw subst_instance_arity_up. cbn in iht, ihu, icT |- *.
    eapply conv_UpA; [exact iht|exact ihu|exact icT| |exact icg].
    refine (eq_sort_subst_instance _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|exact hs].
  - intros Γ na sA sB A B na' sA' sB' A' B' s s' g a X hB ihB ha iha hc hh ihh hr ihr u univs cu.
    specialize (ihr _ _ cu). specialize (ihh _ _ cu).
    rw subst_instance_up_at in ihr. cbn in ihr. rw !subst_instance_subst in ihr. cbn in ihr.
    cbn in ihh.
    rw subst_instance_up_at. cbn. rw !subst_instance_subst. cbn.
    eapply conv_upA_beta.
    + exact (lt_su (j := j_vass_s na A sA) X cu).
    + specialize (ihB _ _ cu). now rw subst_instance_cons in ihB.
    + exact (iha _ _ cu).
    + exact (subst_instance_arity_concl u B' s hc).
    + exact ihh.
    + exact ihr.
  (* C43. conv_up_Ind.  Both nodes are saturated; the two instances compose
     with the substituted one as in [conv_Ind], position by position. *)
  - intros Γ i ui ui' args args' mdecl idecl v s' wfΓ hdecl hv hm cup cup' hcmp
      ha ha' hsh hws hle heq u univs cu.
    cbn. rw subst_instance_univ_two.
    eapply conv_up_Ind.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + exact hv.
    + exact hm.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + exact (cuiv_su hcmp cu).
    + pose proof (c := ctx_inst_su ha cu).
      rw -rev_subst_instance subst_instance_ind_telescope in c. exact c.
    + pose proof (c := ctx_inst_su ha' cu).
      rw -rev_subst_instance subst_instance_ind_telescope in c. exact c.
    + apply All2_map. eapply All2_impl; [exact hsh|].
      intros x y []; cbn; constructor.
    + eapply (wf_sort_subst_instance Σ); tea; exact wfΣ1.
    + assert (h : leq_sort (global_ext_constraints (Σ.1, univs))
                    ((ind_sort idecl)@[ui])@[u] s'@[u]).
      { refine (leq_sort_subst_instance _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]. }
      change (((ind_sort idecl)@[ui])@[u]) with (subst_instance_sort u (subst_instance_sort ui (ind_sort idecl))) in h.
      rw subst_instance_univ_two in h. exact h.
    + assert (h : eq_sort (global_ext_constraints (Σ.1, univs))
                    ((ind_sort idecl)@[ui'])@[u] s'@[u]).
      { refine (eq_sort_subst_instance _ _ u _ _ _ _); [now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2)|eassumption]. }
      change (((ind_sort idecl)@[ui'])@[u]) with (subst_instance_sort u (subst_instance_sort ui' (ind_sort idecl))) in h.
      rw subst_instance_univ_two in h. exact h.
  (* C44. conv_Construct_irr.  The two typings by induction, the walk as
     for [conv_Construct]. *)
  - intros Γ i k ui ui' pars pars' fields fields' mdecl idecl cdecl v T wfΓ hdecl hv
      cup cup' hcmp hl hl' ht iht ht' iht' ha u univs cu.
    have ih1 := iht _ _ cu. have ih2 := iht' _ _ cu.
    change ((tConstruct i k ui (pars ++ fields))@[u])
      with (tConstruct i k ui@[u] (map (subst_instance u) (pars ++ fields))) in *.
    change ((tConstruct i k ui' (pars' ++ fields'))@[u])
      with (tConstruct i k ui'@[u] (map (subst_instance u) (pars' ++ fields'))) in *.
    rw !map_app in ih1, ih2 |- *.
    eapply conv_Construct_irr.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + exact hv.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + exact (cuiv_su hcmp cu).
    + now len.
    + now len.
    + exact ih1.
    + exact ih2.
    + pose proof (c := conv_ctx_inst_su ha cu).
      rw -rev_subst_instance subst_instance_cstr_telescope !map_app in c. exact c.
  - intros Γ ind value T ht iht hv ihv u univs cu.
    cbn. rw instance_nat_literal_view.
    eapply conv_nat_view;[exact (iht _ _ cu)|].
    pose proof (ihv _ _ cu) as viewed.
    now rw instance_nat_literal_view in viewed.
  - intros Γ n p e T hs ihs he ihe u univs cu.
    pose proof (ihs _ _ cu) as h1. pose proof (ihe _ _ cu) as h2.
    cbn [subst_instance subst_instance_constr] in h1 |- *.
    eapply conv_str_view;[exact h1|exact h2].

Qed.

(** ** The convenient corollaries *)

Lemma typing_subst_instance {Γ t A u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  Σ ⨾ Γ ⊢ t : A ->
  (Σ.1, univs) ⨾ Γ@[u] ⊢ t@[u] : A@[u].
Proof using All.
  intros cu h. exact (fst typing_convSpec0_subst_instance _ _ _ h _ _ cu).
Qed.

Lemma convSpec0_subst_instance {Γ  t v A u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  @convSpec0 cf gc typing Σ Γ  t v A ->
  @convSpec0 cf gc typing (Σ.1, univs) Γ@[u]  t@[u] v@[u] A@[u].
Proof using All.
  intros cu h. exact (snd typing_convSpec0_subst_instance _ _ _ _ h _ _ cu).
Qed.

Lemma wf_local_subst_instance {Γ u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  wf_local Σ Γ ->
  wf_local (Σ.1, univs) Γ@[u].
Proof using All.
  intros cu h.
  eapply wfl_su; [|exact cu].
  eapply All_local_env_impl; [exact h|].
  intros Δ j Hj. eapply lift_typing_impl; [exact Hj|].
  intros t T HT. split; [exact HT|].
  intros u' univs' cu'. exact (typing_subst_instance cu' HT).
Qed.

End SubstInstanceTyping.

(* ------------------------------------------------------------------------ *)
(** * The declaration-level corollaries                                       *)
(* ------------------------------------------------------------------------ *)

Section Decl.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.

Lemma typing_subst_instance' Σ φ Γ t T u univs :
  wf_ext_wk (Σ, univs) ->
  (Σ, univs) ⨾ Γ ⊢ t : T ->
  consistent_instance_ext (Σ, φ) univs u ->
  (Σ, φ) ⨾ Γ@[u] ⊢ t@[u] : T@[u].
Proof using All.
  intros wfΣ h cu.
  exact (typing_subst_instance (Σ := (Σ, univs)) (wfΣ := wfΣ) (univs := φ) cu h).
Qed.

Lemma typing_subst_instance_decl Σ Γ t T c decl u :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ⨾ Γ ⊢ t : T ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  Σ ⨾ Γ@[u] ⊢ t@[u] : T@[u].
Proof using All.
  destruct Σ as [Σ φ]. intros wfΣ look h cu.
  eapply typing_subst_instance'; tea.
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

Lemma convSpec0_subst_instance_decl Σ Γ  t v A c decl u :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  @convSpec0 cf gc typing (Σ.1, universes_decl_of_decl decl) Γ  t v A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  @convSpec0 cf gc typing Σ Γ@[u]  t@[u] v@[u] A@[u].
Proof using All.
  destruct Σ as [Σ φ]. intros wfΣ look h cu.
  unshelve eapply (convSpec0_subst_instance
                     (Σ := (Σ, universes_decl_of_decl decl)) (univs := φ) cu h).
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

Lemma wf_local_subst_instance_decl Σ Γ c decl u :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Γ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  wf_local Σ Γ@[u].
Proof using All.
  destruct Σ as [Σ φ]. intros wfΣ look h cu.
  unshelve eapply (wf_local_subst_instance
                     (Σ := (Σ, universes_decl_of_decl decl)) (univs := φ) cu h).
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

End Decl.

End AbstractPositivity.

Set Default Goal Selector "!".
