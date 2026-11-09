(* Distributed under the terms of the MIT license. *)
(** * Branch types are chain related when the returns are

    The chain counterpart of [case_branch_type_params_conv]: with explicit
    lifts, two case returns at different sorts are related by a chain rather
    than by a conversion, and so are the two branch types they induce. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICAlphaAdmissible
  PCUICConversionBoundary PCUICTelescopeWf PCUICLiftSubst PCUICAnnotatedProjection
  PCUICSubslet PCUICSubstitution PCUICContextSubst PCUICCtxInst PCUICAnnotatedBeta
  PCUICBranchInstantiation PCUICIrrelevantIota PCUICAnnotatedSpine
  PCUICGlobalEnv
  PCUICAnnotatedTypingBoundary
  PCUICOnFreeVars PCUICSigmaCalculus PCUICAnnotatedTypingUnique
  PCUICCaseInstantiation PCUICAnnotatedCumulTyping
  PCUICEquality.
From MetaRocq.SafeChecker Require Import PCUICCaseParameters.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningEnvTyp
  PCUICClosedTyp
  PCUICSubstCongr
  PCUICWeakeningTyp
  PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv
  PCUICUnivSubstitutionConv
  PCUICAlphaCase PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification PCUICComputationalNormalSound
  PCUICDeepNormal PCUICNormalForms PCUICNormalInjectivity PCUICNormalSound
  PCUICConstructorObserver PCUICNormalComparisonSteps.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect Lia.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section BranchChain.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Lemma case_branch_type_params_chain (w : wf Σ) {Γ} {ci : case_info}
    {md id p p' br br' k cd}
    (elen : #|case_predicate_context ci.(ci_ind) md id p'|
      = #|case_predicate_context ci.(ci_ind) md id p|)
    (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
    (cacheL : eq_context_upto_names p.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id))
    (cacheR : eq_context_upto_names p'.(pcontext)
      (ind_predicate_context ci.(ci_ind) md id))
    (alphaL : eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cd))
    (hwfbL : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd))
    (* the right branch's context, so that its type can be read in the left *)
    (ccb : cumul_ctx Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd)
      (Γ ,,, case_branch_context ci.(ci_ind) md p'
        (forget_types br'.(bcontext)) cd))
    (* the two lifted predicate contexts, inside the left branch's *)
    (ccp : conv_ctx Σ
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd
        ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
      (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd
        ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd))
    (* the two returns, and their comparison in the LEFT predicate context *)
    (hretL : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) (tSort p.(psort)))
    (hretR : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p')
      p'.(preturn) (tSort p'.(psort)))
    (cret : PCUICConversionChain.Chain Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
      p.(preturn) p'.(preturn))
    (* each branch type's sorting, in its own branch context *)
    (hsortedL : typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p
        (forget_types br.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
      (tSort p.(psort)))
    (hsortedR : typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p'
        (forget_types br'.(bcontext)) cd)
      (case_branch_type ci.(ci_ind) md id p' br'
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
      (tSort p'.(psort)))
    (* and the two spines, related *)
    (hsub : forall τL τR,
      make_context_subst (List.rev (case_branch_spine_tel ci.(ci_ind) md id p cd))
        (branch_type_spine_args ci.(ci_ind) md p k cd) [] = Some τL ->
      make_context_subst (List.rev (case_branch_spine_tel ci.(ci_ind) md id p' cd))
        (branch_type_spine_args ci.(ci_ind) md p' k cd) [] = Some τR ->
      conv_subslet2 (Σ := Σ)
        (Γ ,,, case_branch_context ci.(ci_ind) md p
          (forget_types br.(bcontext)) cd) τL τR
        (case_branch_spine_tel ci.(ci_ind) md id p cd)
        (case_branch_spine_tel ci.(ci_ind) md id p' cd)) :
  PCUICConversionChain.Chain Σ
    (Γ ,,, case_branch_context ci.(ci_ind) md p
      (forget_types br.(bcontext)) cd)
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
    (case_branch_type ci.(ci_ind) md id p' br'
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2.
Proof.
  set (n := #|cd.(cstr_args)|) in *.
  set (predctxL := case_predicate_context ci.(ci_ind) md id p) in *.
  set (predctxR := case_predicate_context ci.(ci_ind) md id p') in *.
  set (brctxL := case_branch_context ci.(ci_ind) md p
    (forget_types br.(bcontext)) cd) in *.
  (* the branch's context is as long as the constructor's arguments *)
  assert (lengthBranch : #|brctxL| = n).
  { rw /brctxL (case_branch_context_eq alphaL) /inst_case_branch_context
      inst_case_context_length.
    pose proof (All2_length alphaL) as lengths.
    rw cstr_branch_context_length in lengths. exact lengths. }
  (* the right branch type, read in the LEFT branch's context *)
  pose proof (hsortedR' := context_cumulativity_typing (wfΣ := w) ccb hwfbL
    hsortedR).
  (* each side's walk, read back off its sorting *)
  rw case_branch_type_snd in hsortedL, hsortedR'.
  assert (walkL : ctx_inst (typing Σ) (Γ ,,, brctxL)
    (branch_type_spine_args ci.(ci_ind) md p k cd)
    (List.rev (case_branch_spine_tel ci.(ci_ind) md id p cd))).
  { eapply ctx_inst_of_app_spine;
      [exact (branch_type_spine_arity w hd cacheL)|exact hsortedL]. }
  assert (walkR : ctx_inst (typing Σ) (Γ ,,, brctxL)
    (branch_type_spine_args ci.(ci_ind) md p' k cd)
    (List.rev (case_branch_spine_tel ci.(ci_ind) md id p' cd))).
  { eapply ctx_inst_of_app_spine;
      [exact (branch_type_spine_arity w hd cacheR)|exact hsortedR']. }
  (* the two returns, weakened past the branch's context *)
  assert (hliftL : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (lift n #|predctxL| p.(preturn)) (tSort p.(psort))).
  { pose proof (h := weakening_typing (wfΣ := w) (Γ := Γ) (Γ' := predctxL)
      (Γ'' := brctxL) hwfbL hretL).
    rw lengthBranch in h. exact h. }
  assert (hliftR : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd)
    (lift n #|predctxL| p'.(preturn)) (tSort p'.(psort))).
  { pose proof (h := weakening_typing (wfΣ := w) (Γ := Γ) (Γ' := predctxR)
      (Γ'' := brctxL) hwfbL hretR).
    rw lengthBranch elen in h. exact h. }
  assert (hsortL : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (tSort p.(psort)) (tSort (Sort.super p.(psort)))).
  { apply type_Sort; [exact (typing_wf_local hliftL)
                     |exact (typing_wf_sort w hliftL)]. }
  assert (hsortR : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p' cd)
    (tSort p'.(psort)) (tSort (Sort.super p'.(psort)))).
  { apply type_Sort; [exact (typing_wf_local hliftR)
                     |exact (typing_wf_sort w hliftR)]. }
  (* beta on each side *)
  destruct (annotated_beta_telescope (wfΣ := w) walkL hliftL hsortL)
    as [τL [hmL cbetaL]].
  destruct (annotated_beta_telescope (wfΣ := w) walkR hliftR hsortR)
    as [τR [hmR cbetaR]].
  pose proof (hrel := hsub τL τR hmL hmR).
  pose proof (hsubL := conv_subslet2_left hrel).
  (* the returns' chain, weakened and then substituted *)
  assert (cliftret : PCUICConversionChain.Chain Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (lift n #|predctxL| p.(preturn)) (lift n #|predctxL| p'.(preturn))).
  { pose proof (h := PCUICNormalSound.chain_weakening w (Γ := Γ)
      (Γ' := predctxL) (Γ'' := brctxL) hwfbL cret).
    rw lengthBranch in h. exact h. }
  assert (csubst1 : PCUICConversionChain.Chain Σ (Γ ,,, brctxL)
    (subst0 τL (lift n #|predctxL| p.(preturn)))
    (subst0 τL (lift n #|predctxL| p'.(preturn)))).
  { exact (PCUICArityRaise.chain_substitution w (Δ := []) hsubL cliftret). }
  (* and the same return, carried from one substitution to the other *)
  assert (hmid : typing Σ (Γ ,,, brctxL
      ,,, case_branch_spine_tel ci.(ci_ind) md id p cd)
    (lift n #|predctxL| p'.(preturn)) (tSort p'.(psort))).
  { exact (context_cumulativity_typing (wfΣ := w) (conv_ctx_cumul_ctx ccp)
      (typing_wf_local hliftL) hliftR). }
  assert (csubst2 : cumulSpec0 typing Σ (Γ ,,, brctxL) Conv
    (subst0 τL (lift n #|predctxL| p'.(preturn)))
    (subst0 τR (lift n #|predctxL| p'.(preturn))) (tSort p'.(psort))).
  { exact (typing_subst_congr_list2 (wfΣ := w) hwfbL
      (typing_wf_local hliftR)
      (conv_ctx_cumul_ctx (conv_ctx_sym (typing_wf_local hliftL)
        (typing_wf_local hliftR) ccp))
      hrel hmid). }
  (* the two heads, in the shape beta reads them *)
  assert (eheadL : lift0 n (case_motive predctxL p)
    = it_mkLambda_or_LetIn (case_branch_spine_tel ci.(ci_ind) md id p cd)
        (tSort p.(psort)) (Sort.super p.(psort))
        (lift n #|predctxL| p.(preturn))).
  { rw /case_motive /case_branch_spine_tel lift_it_mkLambda_or_LetIn
      Nat.add_0_r. reflexivity. }
  assert (eheadR : lift0 n (case_motive predctxR p')
    = it_mkLambda_or_LetIn (case_branch_spine_tel ci.(ci_ind) md id p' cd)
        (tSort p'.(psort)) (Sort.super p'.(psort))
        (lift n #|predctxL| p'.(preturn))).
  { rw /case_motive /case_branch_spine_tel lift_it_mkLambda_or_LetIn
      Nat.add_0_r elen. reflexivity. }
  (* and now the chain *)
  rw !case_branch_type_snd eheadL eheadR.
  eapply PCUICConversionChain.chain_cons; [exact (_; cbetaL)|].
  eapply PCUICConversionChain.chain_trans; [exact csubst1|].
  eapply PCUICConversionChain.chain_cons; [exact (_; csubst2)|].
  eapply PCUICConversionChain.chain_cons; [exact (_; cumul_Sym _ _ _ _ _ _ _ cbetaR)|].
  apply PCUICConversionChain.chain_nil.
Qed.

End BranchChain.
