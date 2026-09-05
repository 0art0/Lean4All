(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCumulativitySpec PCUICTyping.

(** * First milestone: the typed cumulativity relation implies typing.

    [cumulSpec0] is the *typed* conversion/cumulativity judgement
    [Σ ;;; Γ ⊢ t ≤s[pb] u : A].  Every one of its 29 rules is supposed to
    mirror the premises of the corresponding [type_*] rule, so that both
    sides of a derivation are typeable at [A].  This file proves as much of
    that as the metatheory available on this branch allows.

    ** Shape of the proof.

    A [Conv]-only or [Cumul]-only induction is impossible: [cumul_Sym] takes
    a [Conv] derivation to an arbitrary [pb].  So everything is derived from
    a single generalised workhorse [cumulSpec0_typing], quantified over [pb],
    and the two exported corollaries are [Qed] instances of it.

    ** Added hypothesis: [wf Σ].  (documented decision)

    The statement is FALSE without it.  Witness: [cumul_delta] concludes
    [Σ ;;; Γ ⊢ tConst c u ≤s[pb] body@[u] : decl.(cst_type)@[u]] from
    [typing Σ Γ (tConst c u) (decl.(cst_type)@[u])] and
    [decl.(cst_body) = Some body].  [type_Const] never inspects [cst_body],
    so in an ill-formed [Σ] declaring, say, [c : Prop := tRel 0], the left
    side is typeable while [body@[u] = tRel 0] is not typeable at
    [decl.(cst_type)@[u]] in the empty context.  The same applies to every
    rule that reads a global declaration ([cumul_Ind], [cumul_Construct],
    [cumul_Case], the [iota] rules, [cumul_proj], [cumul_η_record]).
    [wf Σ] is therefore added to the workhorse and, minimally, to the two
    corollaries.  It is *not* used by any of the cases that are actually
    closed below -- it is there to make the statement true, not to make any
    proof easier.

    [wf_local Σ Γ] is deliberately NOT added: it is never needed.  Every rule
    either carries [All_local_env (lift_typing1 (typing Σ)) Γ] as a premise
    or carries a [typing] premise in [Γ], from which [typing_wf_local] gives
    it.

    ** Honesty.

    No [Axiom]/[Parameter]/[Hypothesis] is introduced.  Each obligation that
    the available metatheory cannot discharge is closed by a single [admit],
    immediately preceded by a comment naming the missing ingredient, and the
    workhorse ends with [Admitted].  See the table at the end of the file. *)

(* ------------------------------------------------------------------------ *)
(** ** Two small universe lemmas, used only by the [cumul_Sort] case.        *)
(* ------------------------------------------------------------------------ *)

Lemma wf_sort_super {cf : checker_flags} (Σ : global_env_ext) s :
  wf_sort Σ s -> wf_sort Σ (Sort.super s).
Proof.
  destruct s as [|u].
  - intros _ l hl.
    apply LevelExprSet.singleton_spec in hl. subst l.
    apply global_ext_levels_InSet.
  - intros hu l hl.
    unfold Universe.succ in hl.
    apply (proj1 (Universe.map_spec _ _ _)) in hl as [l' [hl' ->]].
    cbn. now apply hu.
Qed.

Lemma compare_sort_leq_sort {cf : checker_flags} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> leq_sort Σ s s'.
Proof.
  destruct pb; cbn; [|trivial].
  destruct s as [|u], s' as [|u']; cbn; try trivial.
  apply eq_universe_leq_universe.
Qed.

Lemma compare_sort_super {cf : checker_flags} (Σ : global_env_ext) pb s s' :
  compare_sort Σ pb s s' -> compare_sort Σ Cumul (Sort.super s) (Sort.super s').
Proof.
  intro h. cbn. apply leq_sort_super.
  now eapply compare_sort_leq_sort with (pb := pb).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The workhorse.                                                        *)
(* ------------------------------------------------------------------------ *)

Lemma cumulSpec0_typing {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
  Γ pb t u A :
  @cumulSpec0 cf typing Σ Γ pb t u A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof.
  revert Γ pb t u A.
  apply (cumulSpec0_ind_all typing Σ
           (fun Γ pb t u A => (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A))).

  (* --- 1. cumul_Trans -------------------------------------- 2/2 closed -- *)
  - intros Γ pb t u v A hcl _ [ht _] _ [_ hv]. exact (ht, hv).

  (* --- 2. cumul_Sym ---------------------------------------- 2/2 closed -- *)
  - intros Γ pb t u A _ [ht hu]. exact (hu, ht).

  (* --- 3. cumul_Refl --------------------------------------- 2/2 closed -- *)
  - intros Γ pb t A ht. exact (ht, ht).

  (* --- 4. cumul_Cumul -------------------------------------- 2/2 closed -- *)
  - intros Γ pb t u A B s _ [ht hu] hB hAB _.
    (* the rule's premises are literally [type_Cumul]'s last two, and the IH
       types both sides at [A]; so each half is one [type_Cumul] step. *)
    exact (type_Cumul Σ Γ t A B s ht hB hAB,
           type_Cumul Σ Γ u A B s hu hB hAB).

  (* --- 5. cumul_Ind ---------------------------------------- 1/2 closed -- *)
  - intros Γ pb i ui ui' A args args' typs mdecl idecl wfl hdecl hcons hui hargs hty.
    split.
    + (* left: exactly the [typing] premise the rule carries *)
      exact hty.
    + (* needs: inversion of [mkApps (tInd i ui) args : A] onto the inductive
         spine (was PCUICInversion.v / PCUICSpine.v), plus cumulativity of
         inductive types along [cmp_global_instance] (was
         PCUICUnivSubstitutionTyp.v) and validity (was PCUICValidity.v) *)
      admit.

  (* --- 6. cumul_Construct ---------------------------------- 1/2 closed -- *)
  - intros Γ pb i k ui ui' A args args' typs mdecl idecl cdecl wfl hdecl hcons hui hargs hty.
    split.
    + (* left: exactly the [typing] premise the rule carries *)
      exact hty.
    + (* needs: inversion of [mkApps (tConstruct i k ui) args : A] onto the
         constructor spine (was PCUICInversion.v / PCUICSpine.v), plus
         cumulativity of [type_of_constructor] along [cmp_global_instance]
         (was PCUICUnivSubstitutionTyp.v) and validity (was PCUICValidity.v) *)
      admit.

  (* --- 7. cumul_Sort --------------------------------------- 2/2 closed -- *)
  - intros Γ pb s s' wfl ws ws' hs.
    split.
    + (* [tSort s : tSort (Sort.super s)] by [type_Sort], then [type_Cumul]
         through [cumul_Sort] at the two super-sorts. *)
      eapply type_Cumul with (A := tSort (Sort.super s))
                             (s := Sort.super (Sort.super s')).
      * exact (type_Sort Σ Γ s wfl ws).
      * exact (type_Sort Σ Γ (Sort.super s') wfl (wf_sort_super Σ s' ws')).
      * exact (cumul_Sort typing Σ Γ Cumul (Sort.super s) (Sort.super s')
                 wfl (wf_sort_super Σ s ws) (wf_sort_super Σ s' ws')
                 (compare_sort_super Σ pb s s' hs)).
    + exact (type_Sort Σ Γ s' wfl ws').

  (* --- 8. cumul_Const -------------------------------------- 1/2 closed -- *)
  - intros Γ pb c decl ui ui' wfl hdecl hcons hui.
    split.
    + exact (type_Const Σ Γ c ui decl wfl hdecl hcons).
    + (* needs TWO things, neither available here:
         (a) [consistent_instance_ext Σ decl.(cst_universes) ui'], which does
             NOT follow from [cmp_universe_instance (compare_universe Σ Conv)
             ui ui']: the latter only says the universes are equal in the
             model, not that the levels of [ui'] belong to
             [global_ext_levels Σ] nor that the declaration's constraints hold
             at [ui'];
         (b) congruence of *typed* conversion under pointwise-equal universe
             instances, i.e. [Σ ;;; Γ ⊢ decl.(cst_type)@[ui'] ≤s[Cumul]
             decl.(cst_type)@[ui] : tSort _] (the [cumulSpec0] analogue of
             [eq_term_upto_univ_subst_instance], was
             PCUICUnivSubstitutionConv.v). *)
      admit.

  (* --- 9. cumul_App ---------------------------------------- 0/2 closed -- *)
  - intros Γ pb t t' u u' na A B _ [ht ht'] _ [hu hu'].
    split.
    + (* needs: validity (was PCUICValidity.v) to produce the paranoid premise
         [Σ ;;; Γ |- tProd na A B : tSort s] of [type_App] out of
         [Σ ;;; Γ |- t : tProd na A B] *)
      admit.
    + (* needs: validity (as above) AND substitution-congruence for typed
         conversion, [Γ ⊢ u =s u' : A -> Γ ⊢ B{0:=u} =s B{0:=u'} : tSort s]
         (was PCUICSubstitution.v / PCUICConversion.v), to retype
         [tApp t' u' : B{0:=u'}] at [B{0:=u}] *)
      admit.

  (* --- 10. cumul_Lambda ------------------------------------- 1/2 closed -- *)
  - intros Γ pb na na' ty ty' codom s t t' hna hj _ [hty hty'] _ [ht ht'].
    split.
    + (* the rule now carries [lift_typing typing Σ Γ (j_vass na ty)], which is
         exactly [type_Lambda]'s first premise (relevance included); the body
         IH supplies the second. *)
      exact (type_Lambda Σ Γ na ty t codom hj ht).
    + (* still out of reach: the new [lift_typing] premise pins the sort and
         relevance of the LEFT binder [na], [ty] only, so [type_Lambda] on the
         right side needs [lift_typing typing Σ Γ (j_vass na' ty')] as well,
         and then context conversion for typing (was
         PCUICContextConversion.v) to move [t' : codom] from [Γ ,, vass na ty]
         to [Γ ,, vass na' ty'], plus congruence of conversion for [tProd] and
         validity to retype [tLambda na' ty' t' : tProd na' ty' codom] at
         [tProd na ty codom] *)
      admit.

  (* --- 11. cumul_Prod -------------------------------------- 1/2 closed -- *)
  - intros Γ pb na na' a a' b b' s1 s2 hna hj _ [ha ha'] _ [hb hb'].
    split.
    + (* the rule now carries [lift_typing typing Σ Γ (j_vass_s na a s1)],
         which is exactly [type_Prod]'s first premise (relevance included);
         the codomain IH supplies the second. *)
      exact (type_Prod Σ Γ na a b s1 s2 hj hb).
    + (* needs: [lift_typing typing Σ Γ (j_vass_s na' a' s1)] for the RIGHT
         binder -- the rule pins the sort/relevance only for [na], [a] -- so
         one still needs [isSortRel s1 na'.(binder_relevance)] out of
         [eq_binder_annot na na'] together with a sort for [a'] (available
         from [ha'] only up to uniqueness of sorts, was PCUICPrincipality.v),
         plus context conversion for typing (was PCUICContextConversion.v) to
         move [b' : tSort s2] from [Γ ,, vass na a] to [Γ ,, vass na' a'] *)
      admit.

  (* --- 12. cumul_LetIn ------------------------------------- 1/2 closed -- *)
  - intros Γ pb na na' t t' ty ty' codom s u u' hna hj
      _ [ht ht'] _ [hty hty'] _ [hu hu'].
    split.
    + (* the rule now carries [lift_typing typing Σ Γ (j_vdef na t ty)], which
         is exactly [type_LetIn]'s first premise (relevance included); the body
         IH supplies the second. *)
      exact (type_LetIn Σ Γ na t ty u codom hj hu).
    + (* needs: context conversion for typing (was PCUICContextConversion.v)
         to move [u' : codom] from [Γ ,, vdef na t ty] to
         [Γ ,, vdef na' t' ty'], plus conversion congruence for [tLetIn] *)
      admit.

  (* --- 13. cumul_Case -------------------------------------- 1/2 closed -- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices mdecl idecl predctx ptm
      hdecl hret hside hbrty hp _ [hc hc'] hbrs.
    split.
    + (* left: the rule now mirrors [type_Case] exactly *)
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hc hside hbrty).
    + (* needs: context conversion for typing (was PCUICContextConversion.v)
         to transport [case_side_conditions] / [case_branch_typing] from [p]
         to [p'] along [cumul_predicate], and conversion of the motive
         [mkApps ptm _] with the one built from [p'] (was
         PCUICSpine.v / PCUICConversion.v) *)
      admit.

  (* --- 14. cumul_Proj -------------------------------------- 1/2 closed -- *)
  - intros Γ pb p c c' ui mdecl idecl cdecl pdecl args hdecl hlen _ [hc hc'].
    split.
    + exact (type_Proj Σ Γ p c ui mdecl idecl cdecl pdecl args hdecl hc hlen).
    + (* [type_Proj] gives [tProj p c' : subst0 (c' :: List.rev args) ...];
         needs substitution-congruence for typed conversion to identify it
         with [subst0 (c :: List.rev args) ...] (was PCUICSubstitution.v /
         PCUICConversion.v), plus validity for the [type_Cumul] step *)
      admit.

  (* --- 15. cumul_Fix --------------------------------------- 2/2 closed -- *)
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    split.
    + exact (type_Fix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf).
    + (* The rule now carries the guard, [wf_fixpoint], [on_def_type] and
         [on_def_body] for [mfix'] as well, so [type_Fix] applies to [mfix'] at
         [decl'.(dtype)] for the [decl'] that [cumul_mfixpoint] pairs with
         [decl].  [cumul_mfixpoint] also gives [decl.(dtype) ≤s[Conv]
         decl'.(dtype) : tSort s] with both sides typed at [tSort s], so
         [cumul_Sym] + [type_Cumul] retype at [decl.(dtype)]. *)
      destruct (All2_nth_error_Some _ _ hmfix hnth)
        as [decl' [hnth' [s [[hcty [hdty hdty']] _]]]].
      eapply type_Cumul with (A := decl'.(dtype)) (s := s).
      * exact (type_Fix Σ Γ mfix' idx decl' wfl hg' hnth' hty' hbod' hwf').
      * exact hdty.
      * exact (cumul_Sym typing Σ Γ Cumul _ _ _ hcty).

  (* --- 16. cumul_CoFix ------------------------------------- 2/2 closed -- *)
  - intros Γ pb mfix mfix' idx decl hnth wfl hg hg' hty hbod hty' hbod' hwf hwf' hmfix.
    split.
    + exact (type_CoFix Σ Γ mfix idx decl wfl hg hnth hty hbod hwf).
    + (* identical to [cumul_Fix] *)
      destruct (All2_nth_error_Some _ _ hmfix hnth)
        as [decl' [hnth' [s [[hcty [hdty hdty']] _]]]].
      eapply type_Cumul with (A := decl'.(dtype)) (s := s).
      * exact (type_CoFix Σ Γ mfix' idx decl' wfl hg' hnth' hty' hbod' hwf').
      * exact hdty.
      * exact (cumul_Sym typing Σ Γ Cumul _ _ _ hcty).

  (* --- 17. cumul_beta -------------------------------------- 0/2 closed -- *)
  - intros Γ pb na A t a B hj hbod ha.
    split.
    + (* needs: validity (was PCUICValidity.v).  [type_App]'s paranoid premise
         is [Σ ;;; Γ |- tProd na A B : tSort s], which by [type_Prod] requires
         [Σ ;;; Γ ,, vass na A |- B : tSort s2]; the rule only gives
         [Σ ;;; Γ ,, vass na A |- t : B]. *)
      admit.
    + (* needs: substitution for typing (was PCUICSubstitution.v) *)
      admit.

  (* --- 18. cumul_zeta -------------------------------------- 0/2 closed -- *)
  - intros Γ pb na A t a B hj hbod.
    split.
    + (* [type_LetIn hj hbod] now applies verbatim, but it concludes at
         [tLetIn na a A B], not at [B{0:=a}].  Closing the gap with
         [type_Cumul] + [cumul_zeta] at the level of types needs a sort for
         [B] in [Γ ,, vdef na a A], i.e. validity (was PCUICValidity.v). *)
      admit.
    + (* needs: substitution for typing (was PCUICSubstitution.v), to turn
         [Σ ;;; Γ ,, vdef na a A |- t : B] into
         [Σ ;;; Γ |- t{0:=a} : B{0:=a}] *)
      admit.

  (* --- 19. cumul_rel --------------------------------------- 1/2 closed -- *)
  - intros Γ pb i body decl wfl hnth hbody.
    split.
    + exact (type_Rel Σ Γ i decl wfl hnth).
    + (* [All_local_env_nth_error] gives
         [Σ ;;; skipn (S i) Γ |- body : decl.(decl_type)];
         needs weakening for typing (was PCUICWeakeningTyp.v) to lift it to
         [Σ ;;; Γ |- lift0 (S i) body : lift0 (S i) decl.(decl_type)] *)
      admit.

  (* --- 20. cumul_iota_rel ---------------------------------- 1/2 closed -- *)
  - intros Γ pb ci mdecl idecl c ui args p ps brs br indices predctx ptm
      hdecl hty hrel hret hside hbrty hbr hlen.
    split.
    + (* the rule now mirrors [type_Case] exactly, and its conclusion type is
         [mkApps ptm (indices ++ [mkApps (tConstruct _ c ui) args])], i.e. the
         one [type_Case] assigns to the whole scrutinee. *)
      exact (type_Case Σ Γ ci p (mkApps (tConstruct ci.(ci_ind) c ui) args) brs
               indices ps mdecl idecl hdecl hret hty hside hbrty).
    + (* needs: subject reduction for iota, i.e. substitution for typing and
         the branch-context computation (was PCUICSubstitution.v /
         PCUICSpine.v / PCUICSR.v) *)
      admit.

  (* --- 21. cumul_iota_irrel -------------------------------- 1/2 closed -- *)
  - intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm
      hdecl hty hirr hret hside hbrty hcd hbr cbty _ [hlift hcbty]
      nargs ci_br get_proj.
    split.
    + (* the rule now carries the full [type_Case] premise set, and here the
         scrutinee [c] is already the whole term, so the conclusion type
         [mkApps ptm (indices ++ [c])] is literally [type_Case]'s. *)
      exact (type_Case Σ Γ ci p c brs indices ps mdecl idecl
               hdecl hret hty hside hbrty).
    + (* needs: typing of [make_projections] (the projection encoding of the
         branch arguments) and subject reduction for the irrelevant iota rule
         (was PCUICSubstitution.v / PCUICSpine.v / PCUICSR.v) *)
      admit.

  (* --- 22. cumul_fix --------------------------------------- 1/2 closed -- *)
  - intros Γ pb mfix idx args narg fn T hty hrel hfix hctor.
    split.
    + (* left: exactly the [typing] premise the rule carries *)
      exact hty.
    + (* needs: subject reduction for fix unfolding (was PCUICSR.v), which in
         turn needs substitution and inversion *)
      admit.

  (* --- 23. cumul_cofix_case -------------------------------- 1/2 closed -- *)
  - intros Γ pb ip p mfix idx args narg fn brs T hty hcofix.
    split.
    + exact hty.
    + (* needs: subject reduction for cofix unfolding under a case
         (was PCUICSR.v) *)
      admit.

  (* --- 24. cumul_cofix_proj -------------------------------- 1/2 closed -- *)
  - intros Γ pb p mfix idx args narg fn T hty hcofix.
    split.
    + exact hty.
    + (* needs: subject reduction for cofix unfolding under a projection
         (was PCUICSR.v) *)
      admit.

  (* --- 25. cumul_delta ------------------------------------- 1/2 closed -- *)
  - intros Γ pb c decl body isdecl ui hty hbody.
    split.
    + exact hty.
    + (* needs: the well-formedness of the declaration of [c] in [wfΣ]
         ([on_constant_decl], giving [Σ ;;; [] |- body : decl.(cst_type)] at
         the declaration's own universes), then universe substitution for
         typing (was PCUICUnivSubstitutionTyp.v) and weakening from [[]] to
         [Γ] (was PCUICWeakeningTyp.v).  This is the obligation that makes
         [wf Σ] necessary in the statement. *)
      admit.

  (* --- 26. cumul_proj -------------------------------------- 1/2 closed -- *)
  - intros Γ pb p args ui arg T hty hnth.
    split.
    + exact hty.
    + (* needs: inversion of the typing of
         [tProj p (mkApps (tConstruct _ 0 ui) args)] onto the constructor
         spine and subject reduction for the projection rule (was
         PCUICInversion.v / PCUICSpine.v / PCUICSR.v) *)
      admit.

  (* --- 27. cumul_PI ---------------------------------------- 2/2 closed -- *)
  - intros Γ pb t u A ht hu hirr. exact (ht, hu).

  (* --- 28. cumul_η_fun ------------------------------------- 2/2 closed -- *)
  - intros Γ pb na t u A B hj ht hu _ _. exact (ht, hu).

  (* --- 29. cumul_η_record ---------------------------------- 2/2 closed -- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hdecl ind ht hu
      nargs build_record get_proj _ _.
    exact (ht, hu).
Admitted.

(* ------------------------------------------------------------------------ *)
(** ** The two exported milestones.

   Both are honest [Qed] derivations from the workhorse above; the only
   difference with the statements they replace is the added [wf Σ], whose
   necessity is argued in the header comment. *)
(* ------------------------------------------------------------------------ *)

(* first milestone *)
Lemma Conversion_implies_typing `{cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ ->
  Σ ;;; Γ |- t =s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof.
  intros wfΣ h. exact (cumulSpec0_typing Σ wfΣ Γ Conv t u A h).
Qed.

Lemma Cumulativity_implies_typing `{cf : checker_flags} (Σ : global_env_ext) Γ t u A :
  wf Σ ->
  Σ ;;; Γ |- t <=s u : A ->
  (Σ ;;; Γ |- t : A) * (Σ ;;; Γ |- u : A).
Proof.
  intros wfΣ h. exact (cumulSpec0_typing Σ wfΣ Γ Cumul t u A h).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** Score card (29 rules x 2 halves = 58 obligations).

   closed 36 / 58.

     #   rule                left        right
     1   cumul_Trans         closed      closed
     2   cumul_Sym           closed      closed
     3   cumul_Refl          closed      closed
     4   cumul_Cumul         closed      closed
     5   cumul_Ind           closed      admit (inversion/spine + univ subst)
     6   cumul_Construct     closed      admit (inversion/spine + univ subst)
     7   cumul_Sort          closed      closed
     8   cumul_Const         closed      admit (consistent_instance for u',
                                                univ-subst conversion)
     9   cumul_App           admit (validity)      admit (validity + subst conv)
    10   cumul_Lambda        closed      admit (j_vass for na' + ctx conv)
    11   cumul_Prod          closed      admit (relevance for na' + ctx conv)
    12   cumul_LetIn         closed      admit (context conversion)
    13   cumul_Case          closed      admit (context conversion)
    14   cumul_Proj          closed      admit (substitution conversion)
    15   cumul_Fix           closed      closed
    16   cumul_CoFix         closed      closed
    17   cumul_beta          admit (validity)      admit (substitution)
    18   cumul_zeta          admit (validity)      admit (substitution)
    19   cumul_rel           closed      admit (weakening)
    20   cumul_iota_rel      closed      admit (subject reduction)
    21   cumul_iota_irrel    closed      admit (subject reduction)
    22   cumul_fix           closed      admit (subject reduction)
    23   cumul_cofix_case    closed      admit (subject reduction)
    24   cumul_cofix_proj    closed      admit (subject reduction)
    25   cumul_delta         closed      admit (wf Σ + univ subst + weakening)
    26   cumul_proj          closed      admit (subject reduction)
    27   cumul_PI            closed      closed
    28   cumul_η_fun         closed      closed
    29   cumul_η_record      closed      closed
*)
