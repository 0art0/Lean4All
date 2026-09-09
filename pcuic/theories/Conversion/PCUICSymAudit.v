(* Distributed under the terms of the MIT license. *)
(** * An audit of the two remaining parked hypotheses of (O5).

    Conversion/PCUICAlgoConvSym.v parks four inference rules of the neutral
    layer as named [Context] hypotheses, "each stated as exactly the motive at
    that head former".  TO_REVIEW.md section 51 records that two of the parked
    hypotheses of that file were defective and that neither defect showed up
    as a build failure:

    - [hNoBlock] is outright FALSE, refuted in Conversion/PCUICNoBlock.v;
    - [hFixSym] and [hCoFixSym] are stated on the BARE derivation, which
      discards the induction hypothesis the case needs, so discharging them at
      their stated type proves symmetry from symmetry.

    This file audits the two that were left, [hConstSym] and [hCaseSym],
    against the same two questions.  Nothing here is assumed by anything else;
    the file is a report with machine checked contents.

    ** Summary of the findings

    [hConstSym] is SOUND.  It is EQUIVALENT, over the rule's own premises, to
    a universe instance congruence for the algorithmic relation at the
    constant's type, [const_univ_congr] below, and that statement mentions no
    symmetry at all: [hConstSym_of_const_univ_congr] and
    [const_univ_congr_of_hConstSym] prove the two directions.  Correspondingly
    the [cn_Const] case of [conv_sym_all] binds NO induction hypothesis, the
    rule having no conversion premise, so nothing is discarded there.  It is
    also satisfiable.  [hConstSym_of_monomorphic] proves it outright, with no
    circular assumption, for every [Σ] whose declared constants are universe
    monomorphic; and [hConstSym_of_completeness] proves it in general from
    COMPLETENESS of the checking layer at a type comparison, the converse of
    (O3), by way of the specification-level congruence
    [typing_univ_instance_congr_decl] of Typing/PCUICUnivInstanceCongr.v and
    [weakening_conv_check_0] of Conversion/PCUICAlgoConvRename.v.  So the debt
    [hConstSym] carries is completeness, and completeness is not symmetry.

    [hCaseSym] has the [hFixSym] defect, and one more besides.

    - It discards three induction hypotheses.  The [cn_Case] case of
      [conv_sym_all] binds [IHp], [IHc] and [IHbrs] and then applies the
      parked hypothesis to a REBUILT [cn_Case], so all three are thrown away.
      [hCaseSym_entails_predicate_swap], [hCaseSym_entails_branches_swap] and
      [hCaseSym_entails_scrutinee_swap] show that the parked statement then
      has to produce exactly what those three supply: each derives, from
      [hCaseSym] and the rule's premises alone, the SWAPPED comparison of the
      predicate, of the branches and of the scrutinee.  None of those is a
      consequence of the premises, so discharging [hCaseSym] at its stated
      type is discharging symmetry from symmetry, as at [cn_Fix].

    - Independently of that, [cn_Case]'s mirror premises are INCOMPLETE.  The
      rule mirrors the return type judgement, the side conditions and the
      branch typing at [p'], but not the SCRUTINEE premise, which is the only
      premise mentioning both the scrutinee and the indices.  Nothing in the
      rule ties [indices'] to [c'], so the swapped rule's scrutinee premise,
      [c' ~W[Conv] c] at the [p'] spine, cannot be built from the premises
      even with all three induction hypotheses in hand.
      [hCaseSym_entails_scrutinee_swap] is the machine checked form of that:
      [hCaseSym] entails a statement about [c'] and [indices'] that the
      premises do not constrain.

    - The usable form is [cn_Case_sym]: it takes the premises of [cn_Case]
      plus [case_swap_data], concludes the motive, and assumes NO symmetry.
      [case_swap_data] holds exactly what the three induction hypotheses give,
      in the LEFT-hand contexts, together with the two context moves and the
      missing scrutinee mirror, which are structural residuals and not
      symmetry.  This is the [cn_Fix_sym] arrangement of
      Conversion/PCUICAlgoConvSymFix.v, transposed.

    ** What is NOT settled here

    Neither hypothesis is refuted.  For [hConstSym] that is decisive: the
    equivalence above turns it into a congruence statement that is proved at
    the specification level and follows here from completeness.  For
    [hCaseSym] it is not: refuting it would mean exhibiting a [cn_Case]
    derivation with no swap at all, which needs a complete inductive
    declaration, and the obstruction found above (the unconstrained
    [indices']) is a reason to suspect the statement is not provable in the
    intended way rather than a proof that it is false. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGlobalEnv
     PCUICCumulTyping PCUICValidityFull PCUICNormal
     PCUICClosed PCUICClosedTyp PCUICWeakeningTyp PCUICWeakeningEnvTyp
     PCUICUnivSubstitutionTyp
     PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx PCUICAlgoConvRename.
From MetaRocq.PCUIC Require Import PCUICUnivInstanceCongr PCUICValidityDecl.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section Audit.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================== *)
(** * [hConstSym]                                                             *)
(* ========================================================================== *)

(** The parked hypothesis, verbatim from Conversion/PCUICAlgoConvSym.v. *)
Definition ConstSymStatement :=
  forall Γ pb c u u' A,
    Σ ;;; Γ ⊢ tConst c u ~N[pb] tConst c u' ▹ A ->
    ∑ B s, (Σ ;;; Γ ⊢ tConst c u' ~N[Conv] tConst c u ▹ B)
           × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).

(** The residual the header of Conversion/PCUICAlgoConvSym.v names: a universe
    instance congruence for the ALGORITHMIC relation, at the type of a
    declared constant.  It mentions no symmetry and no comparison of any
    subterm of [tConst c u], there being none. *)
Definition const_univ_congr :=
  forall Γ c decl u u',
    wf_local Σ Γ ->
    declared_constant Σ c decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    consistent_instance_ext Σ decl.(cst_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    ∑ s, Σ ;;; Γ ⊢ decl.(cst_type)@[u] ≤A[Conv] decl.(cst_type)@[u'] : tSort s.

(** [cn_Const] is the only rule that concludes a comparison of two constants,
    so inverting it returns every premise and pins the inferred type.  Nothing
    is lost by stating the parked hypothesis on the bare derivation. *)
Lemma cn_Const_inv {Γ pb c u u' A} :
  Σ ;;; Γ ⊢ tConst c u ~N[pb] tConst c u' ▹ A ->
  ∑ decl, (A = decl.(cst_type)@[u])
          × wf_local Σ Γ
          × declared_constant Σ c decl
          × consistent_instance_ext Σ decl.(cst_universes) u
          × consistent_instance_ext Σ decl.(cst_universes) u'
          × cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof using Type.
  intro h. depelim h.
  exists decl. repeat split; try eassumption.
Qed.

(** The [conv_ne] half of the swap is FREE: every premise of [cn_Const] is
    either symmetric in the two instances or does not mention them, and the
    universe comparison is at [Conv]. *)
Lemma cn_Const_swap {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u' ~N[pb] tConst c u ▹ decl.(cst_type)@[u'].
Proof using Type.
  intros wfΓ hd hu hu' hcmp.
  eapply cn_Const; [exact wfΓ|exact hd|exact hu'|exact hu|now symmetry].
Qed.

(** So the whole of [hConstSym] is the congruence. *)
Lemma hConstSym_of_const_univ_congr : const_univ_congr -> ConstSymStatement.
Proof using Type.
  intros hcongr Γ pb c u u' A h.
  destruct (cn_Const_inv h) as (decl & -> & wfΓ & hd & hu & hu' & hcmp).
  destruct (hcongr Γ c decl u u' wfΓ hd hu hu' hcmp) as [s hres].
  exists decl.(cst_type)@[u'], s. split; [|exact hres].
  eapply cn_Const_swap; eassumption.
Qed.

(** And conversely, so the two are equivalent.  This is what says the parking
    is HONEST: what [hConstSym] asks for is exactly a congruence, and a
    congruence is not the theorem [hConstSym] is used to prove. *)
Lemma const_univ_congr_of_hConstSym : ConstSymStatement -> const_univ_congr.
Proof using wfΣ.
  intros hsym Γ c decl u u' wfΓ hd hu hu' hcmp.
  assert (h : Σ ;;; Γ ⊢ tConst c u ~N[Conv] tConst c u' ▹ decl.(cst_type)@[u])
    by (eapply cn_Const; eassumption).
  destruct (hsym Γ Conv c u u' _ h) as (B & s & hswap & hres).
  destruct (cn_Const_inv hswap) as (decl' & -> & _ & hd' & _).
  unshelve eapply declared_constant_to_gen in hd; tea.
  unshelve eapply declared_constant_to_gen in hd'; tea.
  rewrite <- (declared_constant_inj _ _ hd hd') in hres.
  exists s. exact hres.
Qed.

(** ** A nonempty class of environments where [hConstSym] holds outright

    The reflexivity of the checking layer at a type, [algo_refl] of
    Conversion/PCUICAlgoConvSym.v, taken as data here so that this file does
    not inherit that file's [hNoBlock], which TO_REVIEW.md section 51 refutes.
    It is not symmetry. *)
Context (hReflTy : forall Γ A s,
            Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] A : tSort s).

(** Validity's own residue, as in Conversion/PCUICAlgoConvSym.v. *)
Context (vg : validity_gaps Σ).

Definition constants_monomorphic :=
  forall c decl, declared_constant Σ c decl ->
                 decl.(cst_universes) = Monomorphic_ctx.

(** A monomorphic constant has only the empty instance, so the two sides of
    the congruence are the SAME term and reflexivity closes it.  There is no
    circularity anywhere in this proof, so [hConstSym] is satisfiable. *)
Lemma const_univ_congr_of_monomorphic :
  constants_monomorphic -> const_univ_congr.
Proof using wfΣ hReflTy vg.
  intros hmono Γ c decl u u' wfΓ hd hu hu' _.
  assert (eu : u = []).
  { unfold consistent_instance_ext, consistent_instance in hu.
    rewrite (hmono _ _ hd) in hu.
    now destruct u. }
  assert (eu' : u' = []).
  { unfold consistent_instance_ext, consistent_instance in hu'.
    rewrite (hmono _ _ hd) in hu'.
    now destruct u'. }
  subst u u'.
  destruct (validity_sort_of_gaps vg (type_Const _ _ _ _ _ wfΓ hd hu)) as [s hs].
  exists s. exact (hReflTy _ _ _ hs).
Qed.

Lemma hConstSym_of_monomorphic : constants_monomorphic -> ConstSymStatement.
Proof using wfΣ hReflTy vg.
  intro h.
  exact (hConstSym_of_const_univ_congr (const_univ_congr_of_monomorphic h)).
Qed.

(** ** And in general, modulo COMPLETENESS

    The congruence is already proved for the SPECIFICATION, in the empty
    context and at the constant's own universes, by
    [typing_univ_instance_congr_decl] of Typing/PCUICUnivInstanceCongr.v.  The
    constant's type is closed, so weakening the algorithmic comparison from
    the empty context to [Γ] is [weakening_conv_check_0] of
    Conversion/PCUICAlgoConvRename.v followed by [lift_closed].  What is left
    between the two is the CONVERSE of (O3), completeness of the checking
    layer at a type comparison.  It is not symmetry, and it is not a
    consequence of anything assumed in Conversion/PCUICAlgoConvSym.v, so this
    settles the shape of the debt [hConstSym] really carries. *)
(* [weakening_conv_check_0] acquired this when [wh_iota_irrel] was added to the
   strategy, so it travels here too; see Conversion/PCUICAlgoConvRename.v. *)
Context (hIotaIrrelRen : whred1_rename_iota_irrel Σ).

Context (hCompleteA : forall Γ A B s,
            Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).

Lemma const_univ_congr_of_completeness : const_univ_congr.
Proof using wfΣ hIotaIrrelRen hCompleteA.
  intros Γ c decl u u' wfΓ hd hu hu' hcmp.
  pose proof (ond := on_declared_constant wfΣ hd).
  destruct ond as (_ & s & hs & _). cbn in hs.
  pose proof (hspec := typing_univ_instance_congr_decl Σ [] decl.(cst_type)
                (tSort s) c (ConstantDecl decl) u u' wfΣ
                (declared_constant_lookup_env (wfΣ := wfΣ) hd) hs hu hu' hcmp).
  cbn in hspec.
  (* the declared type is closed, so lifting it over [Γ] does nothing *)
  assert (hcl : closedn 0 decl.(cst_type)@[u]).
  { rewrite closedn_subst_instance.
    exact (subject_closed hs). }
  assert (hcl' : closedn 0 decl.(cst_type)@[u']).
  { rewrite closedn_subst_instance.
    exact (subject_closed hs). }
  exists s@[u].
  pose proof (halgo := hCompleteA [] _ _ _ hspec).
  assert (hnil : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l; exact wfΓ).
  pose proof (hw := weakening_conv_check_0 (Σ := Σ) (wfΣ := wfΣ)
                hIotaIrrelRen (Γ := []) (Γ' := Γ) hnil halgo).
  rewrite ?app_context_nil_l in hw.
  rewrite (lift_closed _ _ _ hcl), (lift_closed _ _ _ hcl') in hw.
  cbn in hw. exact hw.
Qed.

Lemma hConstSym_of_completeness : ConstSymStatement.
Proof using wfΣ hIotaIrrelRen hCompleteA.
  exact (hConstSym_of_const_univ_congr const_univ_congr_of_completeness).
Qed.

(* ========================================================================== *)
(** * [hCaseSym]                                                              *)
(* ========================================================================== *)

(** The parked hypothesis, verbatim from Conversion/PCUICAlgoConvSym.v. *)
Definition CaseSymStatement :=
  forall Γ pb ci p p' c c' brs brs' A,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ A ->
    ∑ B s, (Σ ;;; Γ ⊢ tCase ci p' c' brs' ~N[Conv] tCase ci p c brs ▹ B)
           × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).

(** Inverting [cn_Case] returns its premises and nothing else.  Read against
    [cn_Const_inv] above, this is the whole difference between the two parked
    hypotheses: three of the premises returned here, the [cumul_predicate],
    the scrutinee comparison and the [cumul_branches], are derivations of the
    very judgements (O5) is about, and the swapped rule needs them the OTHER
    way round.  Inversion does not supply that; the induction hypothesis
    does, and the parked form discards it. *)
Lemma cn_Case_inv {Γ pb ci p p' c c' brs brs' A} :
  Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ A ->
  ∑ mdecl idecl pty ps typs indices indices',
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
    let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
    (A = mkApps ptm (indices ++ [c]))
    × declared_inductive Σ ci.(ci_ind) mdecl idecl
    × (Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps)
    × case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl indices predctx
    × case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl ptm brs
    × (Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps)
    × case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p' ps mdecl idecl indices' predctx'
    × case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p' ps mdecl idecl ptm' brs'
    × cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
        (compare_universe Σ Conv) Γ p p' pty ps
    × (Σ ;;; Γ ⊢ c ~W[Conv] c'
         ▹ mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    (* the scrutinee MIRROR premise, added to [cn_Case] since this file was
       written: it is what [hCaseSym_entails_scrutinee_swap] below showed the
       parked hypothesis was really assuming *)
    × (Σ ;;; Γ ⊢ c' ~W[Conv] c
         ▹ mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices'))
    × cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs' typs.
Proof using Type.
  intro h. depelim h.
  exists mdecl, idecl, pty, ps, typs, indices, indices'.
  exact (eq_refl, (d, (t, (c1, (c2, (t0, (c3, (c4, (c5, (c6, (c7, c8))))))))))).
Qed.

(** ** [hCaseSym] entails the three swapped sub-comparisons

    The [cn_Case] case of [conv_sym_all] binds [IHp], [IHc] and [IHbrs] and
    then applies the parked hypothesis to a REBUILT [cn_Case], discarding all
    three.  The three lemmas below say what that costs: from [hCaseSym] and a
    [cn_Case] derivation alone, each of the three swapped comparisons comes
    back out.  So the parked statement is at least as strong as symmetry at
    the predicate, at the scrutinee and at the branches, and none of those is
    a consequence of the rule's premises; discharging [hCaseSym] at its stated
    type is therefore discharging symmetry from symmetry, exactly as at
    [cn_Fix]. *)

Lemma hCaseSym_entails_predicate_swap :
  CaseSymStatement ->
  forall Γ pb ci p p' c c' brs brs' A,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ A ->
    ∑ pty' ps', cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                  (compare_universe Σ Conv) Γ p' p pty' ps'.
Proof using Type.
  intros hsym Γ pb ci p p' c c' brs brs' A h.
  destruct (hsym Γ pb ci p p' c c' brs brs' A h) as (B & s & hswap & _).
  depelim hswap. now exists pty, ps.
Qed.

Lemma hCaseSym_entails_branches_swap :
  CaseSymStatement ->
  forall Γ pb ci p p' c c' brs brs' A,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ A ->
    ∑ typs', cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
               Γ p' brs' brs typs'.
Proof using Type.
  intros hsym Γ pb ci p p' c c' brs brs' A h.
  destruct (hsym Γ pb ci p p' c c' brs brs' A h) as (B & s & hswap & _).
  depelim hswap. now exists typs.
Qed.

(** The sharpest of the three, and the one that is not only about the
    discarded induction hypothesis.

    [cn_Case]'s mirror premises are INCOMPLETE.  The rule mirrors the return
    type judgement, [case_side_conditions] and [case_branch_typing] at [p'],
    but NOT the scrutinee premise, which is the only one mentioning both the
    scrutinee and the indices.  So nothing in the rule ties [indices'] to
    [c'], and the swapped rule's scrutinee premise, which must read
    [c' ~W[Conv] c] at the [p'] spine, cannot be built even with all three
    induction hypotheses: [IHc] delivers the swapped comparison at whatever
    type IT infers, and identifying that with the [p'] spine is the constraint
    the header of Conversion/PCUICAlgoConvSym.v flags.

    What [hCaseSym] entails is exactly the missing mirror: some [indices'']
    carrying the [p'] side conditions and the swapped scrutinee at the
    corresponding spine. *)
Lemma hCaseSym_entails_scrutinee_swap :
  CaseSymStatement ->
  forall Γ pb ci p p' c c' brs brs' A,
    Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ A ->
    ∑ mdecl idecl ps'' indices'',
      case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p' ps'' mdecl idecl indices''
        (case_predicate_context ci.(ci_ind) mdecl idecl p')
      × (Σ ;;; Γ ⊢ c' ~W[Conv] c
           ▹ mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices'')).
Proof using Type.
  intros hsym Γ pb ci p p' c c' brs brs' A h.
  destruct (hsym Γ pb ci p p' c c' brs brs' A h) as (B & s & hswap & _).
  depelim hswap. exists mdecl, idecl, ps, indices. now split.
Qed.

(* ========================================================================== *)
(** * The usable form of the [cn_Case] case                                   *)
(* ========================================================================== *)

Lemma All3_mix {A B C} {P Q : A -> B -> C -> Type} {l l' l''} :
  All3 P l l' l'' -> All3 Q l l' l'' ->
  All3 (fun x y z => P x y z × Q x y z) l l' l''.
Proof using Type.
  induction 1 as [|x y z l1 l2 l3 hd _ ih]; intro hq; depelim hq;
    constructor; [now split|now apply ih].
Qed.

(** What the swap consumes.

    The first three fields are exactly what the three induction hypotheses of
    the [cn_Case] case give, stated in the LEFT-hand contexts, which is where
    the motive puts them.  The last three are structural residuals, and none
    of them is symmetry:

    - the two [ctx_change]s are congruence of [inst_case_context] under the
      predicate's own parameter and instance comparisons, transported to the
      context relation (O12) consumes;
    - the scrutinee field is the mirror premise [cn_Case] does not carry, the
      one [hCaseSym_entails_scrutinee_swap] extracts. *)
Definition case_swap_data Γ (ci : case_info) p p' c c' brs brs' pty typs ps
    indices' :=
  (* (IHp, parameters) *)
  All3 (fun t u A => Σ ;;; Γ ⊢ t ≤A[Conv] u : A) p'.(pparams) p.(pparams) pty
  (* (IHp, return type), in the LEFT predicate context *)
  × (Σ ;;; Γ ,,, inst_case_predicate_context p
       ⊢ p'.(preturn) ≤A[Conv] p.(preturn) : tSort ps)
  (* (IHbrs), in the LEFT branch contexts, with the move to the right ones *)
  × All3 (fun br br' ty =>
        (Σ ;;; Γ ,,, inst_case_branch_context p br
           ⊢ br'.(bbody) ≤A[Conv] br.(bbody) : ty)
        × @ctx_change cf Σ (Γ ,,, inst_case_branch_context p' br')
            (Γ ,,, inst_case_branch_context p br)) brs brs' typs
  (* the predicate context move *)
  × @ctx_change cf Σ (Γ ,,, inst_case_predicate_context p')
      (Γ ,,, inst_case_predicate_context p)
  (* the mirror premise the rule does not carry *)
  × (Σ ;;; Γ ⊢ c' ~W[Conv] c
       ▹ mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices')).

(** The predicate, the other way round.  Nothing here assumes symmetry: the
    parameters and the return type come from the induction hypothesis, the
    universe instance and the context alpha equality are symmetric outright,
    and the return type is moved by (O12). *)
Lemma cumul_predicate_swap {Γ ci p p' c c' brs brs' pty typs ps indices'} :
  cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
    (compare_universe Σ Conv) Γ p p' pty ps ->
  case_swap_data Γ ci p p' c c' brs brs' pty typs ps indices' ->
  cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
    (compare_universe Σ Conv) Γ p' p pty ps.
Proof using wfΣ.
  intros (hpars & huniv & hctx & hret) (spars & sret & _ & sctx & _).
  destruct sctx as [scum swf sbod].
  refine (spars, (_, (_, _))).
  - now symmetry.
  - now symmetry.
  - eapply conv_ctx_change; [exact scum|exact swf|exact sbod|exact sret].
Qed.

(** The branches, the other way round.  Same story branch by branch. *)
Lemma cumul_branches_swap {Γ ci p p' c c' brs brs' pty typs ps indices'} :
  cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs' typs ->
  case_swap_data Γ ci p p' c c' brs brs' pty typs ps indices' ->
  cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p' brs' brs typs.
Proof using wfΣ.
  intros hbrs (_ & _ & sbrs & _ & _).
  unfold cumul_branches, cumul_branch in *.
  pose proof (hmix := All3_mix hbrs sbrs).
  clear hbrs sbrs.
  induction hmix as [|br br' ty l1 l2 l3 hd _ ih]; [constructor|].
  destruct hd as ((eqb & hbod) & (sbod & sctx)).
  destruct sctx as [scum swf sbodies].
  constructor; [|exact ih]. split; [now symmetry|].
  eapply conv_ctx_change; [exact scum|exact swf|exact sbodies|exact sbod].
Qed.

(** The [cn_Case] case of (O5), NON-CIRCULARLY: the premises are those of the
    rule, the symmetric sub-comparisons arrive as [case_swap_data], and the
    residual comparison of the two inferred types arrives as its own argument,
    the way [hAppTy] and [hProjTy] do in Conversion/PCUICAlgoConvSym.v.  This
    is the form to call from inside the mutual induction of that file, with
    [IHp], [IHc] and [IHbrs] supplying the first three fields of
    [case_swap_data].

    [All3] over three lists is not swapped anywhere here: the induction
    hypothesis already delivers the comparisons the other way round at the
    SAME types [pty] and [typs], because the motive of (O5) keeps the type
    index fixed. *)
Lemma cn_Case_sym {Γ ci p p' pty ps c c' brs brs' typs indices indices'
                   mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps) ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  (Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps) ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps mdecl idecl indices' predctx' ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps mdecl idecl ptm' brs' ->
  cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
    (compare_universe Σ Conv) Γ p p' pty ps ->
  cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs' typs ->
  (* the rule's own forward scrutinee premise, which becomes the swapped
     rule's scrutinee MIRROR premise *)
  (Σ ;;; Γ ⊢ c ~W[Conv] c'
     ▹ mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  case_swap_data Γ ci p p' c c' brs brs' pty typs ps indices' ->
  (∑ s, Σ ;;; Γ ⊢ mkApps ptm (indices ++ [c])
          ≤A[Conv] mkApps ptm' (indices' ++ [c']) : tSort s) ->
  ∑ B s, (Σ ;;; Γ ⊢ tCase ci p' c' brs' ~N[Conv] tCase ci p c brs ▹ B)
         × (Σ ;;; Γ ⊢ mkApps ptm (indices ++ [c]) ≤A[Conv] B : tSort s).
Proof using wfΣ.
  intros predctx ptm predctx' ptm' hdecl hret hside hbrty hret' hside' hbrty'
    hp hbrs hscr hdata hty.
  destruct hty as [s hty].
  exists (mkApps ptm' (indices' ++ [c'])), s. split; [|exact hty].
  eapply cn_Case;
    [exact hdecl|exact hret'|exact hside'|exact hbrty'|exact hret|exact hside
    |exact hbrty| | | |].
  - exact (cumul_predicate_swap hp hdata).
  - exact hdata.2.2.2.2.
  - exact hscr.
  - exact (cumul_branches_swap hbrs hdata).
Qed.

End Audit.
