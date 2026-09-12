(* Distributed under the terms of the MIT license. *)

(** * Validity for [type_Case].

    [PCUICValidity.v] proves validity for ten of the sixteen typing rules and
    parks the other five behind [validity_global].  This file closes one of
    them, [type_Case], as far as this branch reaches.

    Upstream reads the conclusion type [mkApps ptm (indices ++ [c])] off
    [PCUICSpine.v]: [ptm = it_mkLambda_or_LetIn predctx p.(preturn)] is a
    telescope, [indices ++ [c]] instantiate it, and a [typing_spine] turns the
    telescope and its arguments into the type of the application.  That file is
    present in the tree but not in [pcuic/_RocqProject.in] and does not
    compile here: it is written against the untyped conversion relation this
    branch deletes.

    So the spine fragment is restated from scratch below, over the typed
    conversion, in the only shape [type_Case] needs: the codomain of the
    telescope is a SORT, [tSort ps], so no cumulativity step is ever needed at
    the end of the spine and the whole [typing_spine] / [ws_cumul_pb] tower
    collapses to a four-lemma chain,

      [type_it_mkProd_or_LetIn_sort]   telescopes of a sort are types
      [type_it_mkLambda_or_LetIn]      lambda-telescopes inhabit them
      [arity_spine] + [type_arity_spine]  applying a telescope
      [arity_spine_it_mkProd_or_LetIn_sort]  a [spine_subst] IS such a spine

    all of them proved here, none of them assumed.

    What is NOT proved here is the inductive-specific step, and it is stated as
    the single hypothesis [case_predicate_spine_subst] at the end: that the
    [ctx_inst] premise of [type_Case] (parameters and indices instantiate the
    parameter-and-index context of the declaration) plus the typing of the
    scrutinee yield a [spine_subst] for the CASE PREDICATE context.  That step
    is where [expand_lets], [smash_context] and the [on_declared_inductive]
    invariants live; upstream spends [PCUICSpine.v] and [PCUICInductives.v] on
    it.  See the comment on the hypothesis for exactly what it says. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICTyping
     PCUICCumulativitySpec PCUICContextSubst PCUICSubslet
     PCUICSubstitution PCUICWfUniverses PCUICValidity.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

Section Spine.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** Telescopes of a sort are types.

    [it_mkProd_or_LetIn Δ (tSort s)] is a type in [Γ] as soon as [Γ ,,, Δ] is
    well formed and [s] is a well formed sort.  Both binders are handled by a
    single typing rule: [type_Prod] for an assumption, and
    [PCUICValidity.type_LetIn_sort] (a [type_LetIn] followed by [cumul_zeta])
    for a definition.  Upstream this is [type_it_mkProd_or_LetIn_sorts], which
    threads a [sorts_local_ctx]; the sorts are already in the [wf_local], so
    threading them is unnecessary and the existential suffices. *)
Lemma type_it_mkProd_or_LetIn_sort {Γ Δ T s} :
  Σ ;;; Γ ,,, Δ |- T : tSort s ->
  ∑ s', Σ ;;; Γ |- it_mkProd_or_LetIn Δ T : tSort s'.
Proof using wfΣ.
  induction Δ as [|d Δ ih] in T, s |- *; cbn.
  - intros ht. now exists s.
  - intros ht.
    pose proof (typing_wf_local ht) as wfΓ'.
    apply All_local_env_tip in wfΓ' as [_ hd].
    destruct d as [na [b|] ty]; cbn in *.
    + (* a definition: [tLetIn] typed at the sort of its body *)
      exact (ih _ _ (type_LetIn_sort hd ht)).
    + (* an assumption: [type_Prod] *)
      pose proof (lift_sorting_extract hd) as hd'.
      refine (ih _ _ (type_Prod Σ _ na ty T _ s hd' ht)).
Qed.

(** ** Lambda-telescopes inhabit product-telescopes.

    Upstream [type_it_mkLambda_or_LetIn]. *)
Lemma type_it_mkLambda_or_LetIn {Γ Δ t T} :
  Σ ;;; Γ ,,, Δ |- t : T ->
  Σ ;;; Γ |- it_mkLambda_or_LetIn Δ t : it_mkProd_or_LetIn Δ T.
Proof using Type.
  induction Δ as [|d Δ ih] in t, T |- *; cbn.
  - trivial.
  - intros ht.
    pose proof (typing_wf_local ht) as wfΓ'.
    apply All_local_env_tip in wfΓ' as [_ hd].
    apply ih.
    destruct d as [na [b|] ty]; cbn in *.
    + exact (type_LetIn Σ _ na b ty t T hd ht).
    + exact (type_Lambda Σ _ na ty t T hd ht).
Qed.


(** ** Applying a telescope.

    [arity_spine Γ T args T'] says: [T] is a product-or-let telescope which,
    applied to [args], lands in [T'].  This is upstream's [arity_spine] minus
    its [arity_spine_conv] constructor (the codomain here is reached on the
    nose, never up to cumulativity, because [type_Case]'s codomain is a sort)
    and plus, in each binder case, the typing witness that this branch's
    [type_App] and [type_Cumul] demand.  Upstream recovers those from validity,
    which is exactly what is being proved; here they are carried in the
    relation and produced by its introduction lemma below. *)
Inductive arity_spine (Γ : context) : term -> list term -> term -> Type :=
| arity_spine_nil T : arity_spine Γ T [] T
| arity_spine_def na a A B B' tl s :
    lift_typing typing Σ Γ (j_vdef na a A) ->
    Σ ;;; Γ ,, vdef na a A |- B : tSort s ->
    arity_spine Γ (B {0 := a}) tl B' ->
    arity_spine Γ (tLetIn na a A B) tl B'
| arity_spine_ass na A B B' hd tl s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- hd : A ->
    arity_spine Γ (B {0 := hd}) tl B' ->
    arity_spine Γ (tProd na A B) (hd :: tl) B'.

Derive Signature for arity_spine.

(** Upstream's [type_mkApps], via [typing_spine].  The [tLetIn] step is a
    [type_Cumul] along [cumul_zeta]; the [tProd] step is [type_App], whose
    paranoid first premise is the sort witness stored in the relation. *)
Lemma type_arity_spine {Γ f T args T'} :
  Σ ;;; Γ |- f : T ->
  arity_spine Γ T args T' ->
  Σ ;;; Γ |- mkApps f args : T'.
Proof using wfΣ.
  intros hf sp. induction sp in f, hf |- *; cbn.
  - exact hf.
  - apply IHsp.
    eapply type_Cumul.
    + exact hf.
    + exact (substitution_let (T := tSort s) t).
    + exact (cumul_zeta typing Σ Γ Cumul na A B a (tSort s) _ l t
               (type_Sort Σ (Γ ,, vdef na a A) s (typing_wf_local t)
                  (typing_wf_sort wfΣ t))).
  - apply IHsp.
    exact (type_App Σ Γ f na A B s hd t hf t0).
Qed.

(** ** A [spine_subst] is such a spine.

    Upstream's record, verbatim. *)
Record spine_subst Γ inst s (Δ : context) := mkSpineSubst {
  spine_dom_wf : wf_local Σ Γ;
  spine_codom_wf : wf_local Σ (Γ ,,, Δ);
  inst_ctx_subst : context_subst Δ inst s;
  inst_subslet : subslet Σ Γ s Δ }.
Arguments spine_dom_wf {Γ inst s Δ}.
Arguments spine_codom_wf {Γ inst s Δ}.
Arguments inst_ctx_subst {Γ inst s Δ}.
Arguments inst_subslet {Γ inst s Δ}.

(** Upstream's [arity_spine_it_mkProd_or_LetIn_Sort], specialised to the
    codomain [tSort ps] (which is stable under the substitutions the induction
    performs, so nothing is lost) and reproved so that the sort witnesses the
    constructors of [arity_spine] now carry are produced along the way, by
    [type_it_mkProd_or_LetIn_sort]. *)
Lemma arity_spine_it_mkProd_or_LetIn_sort {Γ Δ args s ps} :
  wf_sort Σ ps ->
  spine_subst Γ args s Δ ->
  arity_spine Γ (it_mkProd_or_LetIn Δ (tSort ps)) args (tSort ps).
Proof using wfΣ.
  intros wfps [wfΓ wfΓΔ cs subsl].
  revert args s cs subsl wfΓΔ.
  induction Δ using ctx_length_rev_ind; intros args sub cs subsl wfΓΔ.
  - depelim cs. cbn. constructor.
  - rename Γ0 into Δ. rename X into IH.
    (* [d] is the OUTERMOST binder of the telescope, so it is well formed in
       [Γ] and the rest of the telescope lives under it *)
    assert (wfΓΔd : wf_local Σ (Γ ,,, [d] ,,, Δ))
      by (rewrite -app_context_assoc; exact wfΓΔ).
    pose proof wfΓΔd as wfΓd0.
    apply All_local_env_app_inv in wfΓd0 as [wfΓd _].
    apply All_local_env_tip in wfΓd as [_ hdecl].
    (* the telescope under [d], as a type of [Γ ,, d] *)
    destruct (type_it_mkProd_or_LetIn_sort (Γ := Γ ,,, [d]) (Δ := Δ)
                (type_Sort Σ _ ps wfΓΔd wfps)) as [sbod hbod].
    (* the whole telescope, as a type of [Γ] *)
    destruct (type_it_mkProd_or_LetIn_sort (Γ := Γ) (Δ := Δ ++ [d])
                (type_Sort Σ _ ps wfΓΔ wfps)) as [sall hall].
    apply subslet_app_inv in subsl as [subsld subsl'].
    apply context_subst_app in cs as [cs cs'].
    assert (wfsub : wf_local Σ (Γ ,,, subst_context (skipn #|Δ| sub) 0 Δ))
      by exact (substitution_wf_local subsld wfΓΔd).
    rewrite it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /= in hall |- *.
    destruct d as [na [b|] ty]; cbn in hdecl, hbod, hall, cs, cs' |- *.
    + (* a definition: [tLetIn], eliminated by [cumul_zeta] *)
      depelim subsld. depelim subsld.
      rewrite subst_empty in t0. rewrite subst_empty in H.
      eapply (arity_spine_def _ _ _ _ _ _ _ sbod hdecl hbod).
      rewrite /subst1 subst_it_mkProd_or_LetIn /=.
      rewrite -H.
      refine (IH _ _ _ _ cs subsl' wfsub); now len.
    + (* an assumption: [tProd], eliminated by [type_App] *)
      depelim subsld. depelim subsld.
      rewrite subst_empty in t0.
      destruct args as [|a args].
      * exfalso. depelim cs'. now destruct args.
      * cbn in cs, cs'.
        depelim cs'. depelim cs'.
        cbn in H. noconf H. rewrite H0 in H1. noconf H1.
        eapply (arity_spine_ass _ _ _ _ _ _ _ sall hall t0).
        rewrite /subst1 subst_it_mkProd_or_LetIn /=.
        rewrite -H0.
        refine (IH _ _ _ _ cs subsl' wfsub); now len.
Qed.

End Spine.

(** * Validity for [type_Case] *)

Section ValidityCase.
Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** What is missing, stated exactly.

    Everything above is proved.  The one step that is not is the passage from
    the [ctx_inst] premise of [type_Case] to a [spine_subst] for the case
    PREDICATE context, and it is assumed here and nowhere else.

    [case_side_conditions] supplies

      [ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
         (List.rev (subst_instance p.(puinst)
                      (ind_params mdecl ,,, ind_indices idecl)))]

    that is: the parameters and the indices instantiate the parameter and
    index context of the DECLARATION.  What the conclusion type of
    [type_Case] is a telescope over is instead

      [predctx = case_predicate_context ci.(ci_ind) mdecl idecl p]
              = [inddecl :: inst_case_context p.(pparams) p.(puinst)
                              (expand_lets_ctx (ind_params mdecl)
                                               (ind_indices idecl))]

    up to binder names, where [inddecl] is the [as] binder, typed at
    [mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)] once the
    index substitution is applied.  Getting from the first to the second means
    splitting the [ctx_inst] into its parameter and index halves, pushing the
    parameter substitution through [expand_lets_ctx], and recognising the
    [to_extended_list] spine in [ind_predicate_context] as exactly
    [p.(pparams) ++ indices].  That is [ctx_inst_spine_subst],
    [spine_subst_smash], [spine_subst_smash_app_inv] and
    [arity_spine_case_predicate] upstream, spread over [PCUICSpine.v] and
    [PCUICInductives.v], and it rests on the [on_declared_inductive]
    invariants; none of those files is in [pcuic/_RocqProject.in] on this
    branch.

    The hypothesis is strictly weaker than the goal it is used for: it says
    nothing about [p.(preturn)], about the branches, or about the sort [ps],
    and it produces a substitution, not a typing of the case expression's
    type.  It is not the [ind_spine_inversion] of
    [Conversion/PCUICAlgoConvSound.v]: that one goes the other way, inverting
    a typing at an inductive application, and is not implied by this. *)
(** [REDUCTION].  The statement, named so that PCUICValidityFull.v can take
    the same one rather than restate it.  It stays in this file because it
    is phrased over this file's local [spine_subst], which is why it is not
    in Conversion/PCUICOpenStatements.v.  Consumed by PCUICValidityCase
    (case_predicate_spine_subst) and PCUICValidityFull (hCaseSpine). *)
Definition CaseSpineStatement : Type :=
  forall Γ (ci : case_info) p c indices ps mdecl idecl
  (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p),
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                       mdecl idecl indices predctx ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  ∑ s, spine_subst (Σ := Σ) Γ (indices ++ [c]) s predctx.

Context (case_predicate_spine_subst : CaseSpineStatement).

(** ** Validity for [type_Case].

    The binders and the premises are those of [type_Case] in
    [PCUICTyping.v], verbatim, with [wf_local Σ Γ] added.  That extra premise
    is redundant ([typing_wf_local] on the scrutinee gives it); it is kept
    because it is what the induction step that uses this lemma has to hand,
    and because the spine hypothesis below asks for it. *)
Lemma validity_Case Γ ci p c brs indices ps mdecl idecl
    (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p)
    (ptm := it_mkLambda_or_LetIn predctx p.(preturn)) :
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                       mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                     mdecl idecl ptm brs ->
  isType Σ Γ (mkApps ptm (indices ++ [c])).
Proof using wfΣ case_predicate_spine_subst.
  intros wfΓ isdecl hret hc hside _.
  (* the predicate, as a lambda telescope over [predctx] *)
  pose proof (type_it_mkLambda_or_LetIn hret) as hptm.
  (* its type is the corresponding product telescope, whose codomain is a sort *)
  pose proof (typing_wf_sort wfΣ hret) as wfps.
  (* the arguments instantiate that telescope *)
  destruct (case_predicate_spine_subst Γ ci p c indices ps mdecl idecl
              wfΓ isdecl hside hc) as [subst sp].
  eapply has_sort_isType with (s := ps).
  eapply type_arity_spine; [ exact hptm |].
  now eapply arity_spine_it_mkProd_or_LetIn_sort.
Qed.

End ValidityCase.
