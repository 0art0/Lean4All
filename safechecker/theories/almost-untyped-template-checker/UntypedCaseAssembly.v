From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** From the facts a match comparison established to the specification's
    [conv_Case], through [case_comparison_assembled]. The branches, whose
    contexts and types must be related across the two predicates, are the
    remaining obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICGlobalEnv PCUICEquality PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr PCUICRenameTyp
  PCUICWeakeningTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateCaseContextTransport.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements TemplateCheckCompleteness PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedSpineNormal UntypedRecordSoundness UntypedCaseSoundness UntypedNeutralSoundness.
From MetaRocq.Template Require Ast.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes PCUICSafeConversionElChains.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
Import TemplateConversionSimulations.TemplateConversionSpine.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Assembly.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).

Lemma trans_case_inv t ci p c brs : spine_plain t -> trans t = Ast.tCase ci p c brs ->
 ∑ p0 c0 brs0, (strip_up t = tCase ci p0 c0 brs0) × (p = template_erased_predicate p0) × (c = trans c0)
   × (brs = map template_erased_branch brs0).
Proof.
 unfold spine_plain, plain.
 induction t; cbn; intro pl; try discriminate.
 - exact (IHt pl).
 - match goal with |- context [trans ?f] => destruct (trans f) end; discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - intros [= -> <- <- <-]. do 3 eexists. exact (eq_refl, (eq_refl, (eq_refl, eq_refl))).
 - destruct prim as [tag value]. destruct value; discriminate.
 - contradiction.
Qed.

Lemma accepted_convertible Γ t u :
 accepted (Σ := Σ) (declarations := declarations) (trans_local Γ) (trans t) (trans u) ->
 untyped_convertible (Σ := Σ) Γ t u.
Proof. intro h. exact (h eq_refl Γ t u eq_refl eq_refl eq_refl). Qed.

Lemma accepted_all2 Γ xs ys :
 Forall2 (accepted (Σ := Σ) (declarations := declarations) (trans_local Γ)) (map trans xs) (map trans ys) ->
 All2 (untyped_convertible (Σ := Σ) Γ) xs ys.
Proof.
 intro h. apply Forall2_map_inv in h. apply Forall2_All2. eapply Forall2_impl; [exact h|].
 intros a b. exact (accepted_convertible Γ a b).
Qed.

(** The branches: contexts related across the two predicates, bodies compared
    under the left context without types. *)
Record untyped_case_obligations := {
 obligation_branches : forall Γ ci md id p p' c c' brs brs' T U rmd rid,
   declared_inductive Σ ci.(ci_ind) md id ->
   typing Σ Γ (tCase ci p c brs) T -> typing Σ Γ (tCase ci p' c' brs') U ->
   compare_sort Σ Conv p.(psort) p'.(psort) ->
   trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rmd ->
   trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid ->
   case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
     (case_predicate_context ci.(ci_ind) md id p) ->
   case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) md id p'.(pindices)
     (case_predicate_context ci.(ci_ind) md id p') ->
   case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs ->
   case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) md id
     (case_motive (case_predicate_context ci.(ci_ind) md id p') p') brs' ->
   typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)) ->
   typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort p'.(psort)) ->
   cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
   conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
     (List.rev (ind_telescope md id p.(puinst))) ->
   convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)  p.(preturn) p'.(preturn)
     (tSort p.(psort)) ->
   branch_facts (Σ := Σ) (declarations := declarations) (trans_local Γ) ci rmd rid (template_erased_predicate p) 0
     (map template_erased_branch brs) (map template_erased_branch brs') ->
   ∥ ∑ typs, conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A) Γ p brs brs' typs ∥ }.

Theorem case_facts_sound (co : untyped_case_obligations) :
 untyped_case_soundness (Σ := Σ) (declarations := declarations).
Proof.
 intros Γ' ci p p' c c' brs brs' rmd rid facts _ Γ t u -> et eu plT plU A B left right.
 destruct (trans_case_inv _ _ _ _ _ plT (eq_sym et)) as (p0 & c0 & brs0 & e0 & -> & -> & ->).
 destruct (trans_case_inv _ _ _ _ _ plU (eq_sym eu)) as (p1 & c1 & brs1 & e1 & -> & -> & ->).
 rewrite e0 in left |- *. rewrite e1 in right |- *. clear e0 e1 et eu.
 destruct facts as [found instance params indices scrutinee relevances [predctx [predicate returns]] branches].
 cbn [Ast.pparams Ast.pinvert Ast.puinst Ast.pcontext Ast.preturn template_erased_predicate] in *.
 destruct (inversion_tCase (wfΣ := wfΣ) left) as (md & id & indL & ps & declared & hret & hc & side & hbr & hcase).
 destruct (inversion_tCase (wfΣ := wfΣ) right) as (md' & id' & indR & ps' & declared' & hret' & hc' & side' & hbr' & hcase').
 destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
 pose proof side as side0. destruct side0 as [_ wfpred consistent wfpctx cache allowedL _ ind_inst _ _ indicesEq sortEq].
 pose proof side' as side0'. destruct side0' as [_ wfpred' consistent' wfpctx' cache' allowedR _ ind_inst' _ _ indicesEq' sortEq'].
 subst indL indR ps ps'.
 apply template_constraint_instance_accepts in instance.
 pose proof (pairsParams := accepted_all2 Γ _ _ params).
 pose proof (pairsIndices := accepted_all2 Γ _ _ indices).
 pose proof (pairs := All2_app _ _ _ _ _ _ _ pairsParams pairsIndices).
 pose proof (hwΓ := typing_wf_local left).
 pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
 pose proof (walkR := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
   (cmp_instance_sym _ _ instance) hwΓ (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) ind_inst').
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared consistent) as [hw _].
 assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope md id p0.(puinst)))))
   by (rewrite List.rev_involutive; exact hw).
 destruct (untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison Γ (List.rev (ind_telescope md id p0.(puinst))) [] [] [] _ _ hw'
   (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact ind_inst)
   ltac:(rewrite subst_telescope_empty; exact walkR) pairs) as [walk].
 rewrite subst_telescope_empty in walk.
 (* the scrutinees *)
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sc sortedC].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sc' sortedC'].
 destruct (inductive_nodes_conversion wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ _ _ _ instance pairs sortedC sortedC') as [types].
 destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison (accepted_convertible Γ c0 c1 scrutinee)
   hc hc' (PCUICConversionChain.chain_cons (sc; types) (PCUICConversionChain.chain_nil _ _ _))) as [scrutinees].
 (* the returns, in the left predicate context *)
 destruct (template_view_eliminable _ _ (source_environment _ _ _ translated) ci.(ci_ind) md id declared
     (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ left declared))
   as [rmd' [rid' [[block one] found']]].
 rewrite found' in found. injection found as e1 e2. subst rmd' rid'.
 rewrite (template_predicate_context_source wfΣ declared side block one) in predicate.
 injection predicate as <-.
 pose proof (contexts := predicate_context_conversion_from_spines wfΣ declared wfpred wfpred' consistent consistent'
   wfpctx wfpctx' cache cache' instance walk).
 pose proof (hretL := context_conversion_typing (wfΣ := wfΣ) contexts wfpctx hret').
 assert (returnsConv : untyped_convertible (Σ := Σ) (Γ ,,, case_predicate_context ci.(ci_ind) md id p0)
   p0.(preturn) p1.(preturn)).
 { refine (returns eq_refl _ _ _ _ eq_refl eq_refl). unfold trans_local, app_context. symmetry. apply map_app. }
 (* the returns are chain related, hence convertible once raised to the
    supremum of their sorts (as in [PCUICComputationalNormalComparison]) *)
 pose proof (joinRet := returnsConv _ _ hret hretL (inr (_; _; (eq_refl, eq_refl)))).
 destruct (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain
   wfΣ hInj hHeads hNorm hComparison joinRet hret hretL) as [chRet].
 destruct (PCUICSafeConversionElChains.chain_upper_conversion wfΣ hNorm hInj hComparison chRet hret hretL)
   as [[cmin [lcL lcR]] hupper].
 set (U := Sort.sup p0.(psort) p1.(psort)).
 pose proof (hU := wf_sort_sup (typing_wf_sort wfΣ hret) (typing_wf_sort wfΣ hret')).
 destruct (leq_sort_sup_of_common _ cmin _ _ lcL lcR) as [hleL hleR].
 pose proof (hallowed := is_allowed_ind_elimination_sup _ _ _ allowedL allowedR).
 pose proof (cret := hupper U hU hleL hleR).
 destruct (raised_case_parts Σ wfΣ declared hret hc side hbr hU hleL hallowed) as [hretUL [sideUL hbrUL]].
 destruct (raised_case_parts Σ wfΣ declared hret' hc' side' hbr' hU hleR hallowed) as [hretUR [sideUR hbrUR]].
 pose proof (hTL := raised_case_typing Σ wfΣ declared hret hc side hbr hU hleL hallowed).
 pose proof (hTR := raised_case_typing Σ wfΣ declared hret' hc' side' hbr' hU hleR hallowed).
 assert (eU : compare_sort Σ Conv U U) by (cbn; reflexivity).
 (* the branches, under the raised predicates *)
 destruct (co.(obligation_branches) Γ ci md id (lift_predicate p0 U) (lift_predicate p1 U) c0 c1 brs0 brs1 _ _ rmd rid
   declared hTL hTR eU block one sideUL sideUR hbrUL hbrUR hretUL hretUR instance walk cret branches)
   as [[typs cases]].
 (* assembly *)
 pose proof (assembled := case_comparison_assembled wfΣ (p := lift_predicate p0 U) (p' := lift_predicate p1 U)
   hwΓ declared hretUL sideUL hbrUL hc hretUR sideUR hbrUR hc' eU eU instance walk scrutinees cases cret
   normal_ctx_data_eq_refl wfpctx'
   ((conv_ctx_sym (wfΣ := wfΣ) wfpctx wfpctx' contexts)) (contexts)).
 pose proof (hcaseL := type_Case Σ Γ _ p0 c0 brs0 _ _ md id declared hret hc side hbr
   (PCUICAnnotatedSpine.case_type_sorting (wfΣ := wfΣ) declared hret side hc)).
 pose proof (hcaseR := type_Case Σ Γ _ p1 c1 brs1 _ _ md id declared hret' hc' side' hbr'
   (PCUICAnnotatedSpine.case_type_sorting (wfΣ := wfΣ) declared hret' side' hc')).
 pose proof (up0 := conv_case_up typing Σ Γ  _ p0 c0 brs0 U _ hU hleL hTL hcaseL).
 pose proof (mid := conversion_retype wfΣ assembled hTL).
 pose proof (hTR2 := snd (conv_typing wfΣ _  _ _ _ mid)).
 pose proof (up1 := conv_case_up typing Σ Γ  _ p1 c1 brs1 U _ hU hleR hTR hcaseR).
 pose proof (up1' := conversion_retype wfΣ up1 hTR2).
 pose proof (hcl := typing_closed_context hcaseL).
 pose proof (all := conv_Trans typing Σ Γ  _ _ _ _ hcl (conv_Sym typing Σ Γ  _ _ _ up0)
   (conv_Trans typing Σ Γ  _ _ _ _ hcl mid up1')).
 apply sq. exact (conversion_retype wfΣ all left).
Qed.
(** ** Branches

    Each branch body is compared under the left branch's fields, which
    [template_case_branch_application] identifies with the instantiated
    branch context; the right body is typed there by context conversion
    ([reconstructed_branch_context_conversion]). What remains is the
    conversion of the two branch TYPES, the last obligation. *)

Lemma translated_constructor kn ninds npars u id rid k cd' :
 trans_one_ind_body kn ninds npars u id = Some rid ->
 nth_error rid.(Ast.Env.ind_ctors) k = Some cd' ->
 ∑ cd, (nth_error id.(ind_ctors) k = Some cd) × (cd' = trans_constructor_body kn ninds npars u cd).
Proof.
 unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
 intros [= <-]. cbn [Ast.Env.ind_ctors]. rewrite nth_error_map.
 destruct (nth_error (ind_ctors id) k) as [cd|]; [|discriminate].
 intros [= <-]. exists cd. split; reflexivity.
Qed.

Lemma branch_types_conv Γ ci md id p p' c c' brs brs' T U k cd br br'
 (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (ht : typing Σ Γ (tCase ci p c brs) T) (hu : typing Σ Γ (tCase ci p' c' brs') U)
 (esort : compare_sort Σ Conv p.(psort) p'.(psort))
 (cacheP : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
 (cacheP' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
 (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)))
 (hret' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort p'.(psort)))
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (walk : conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (retConv : convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)  p.(preturn) p'.(preturn)
   (tSort p.(psort)))
 (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (cache' : eq_context_upto_names br'.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (wL : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd))
 (wR : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd))
 (sortL : typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
   (case_branch_type ci.(ci_ind) md id p br (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
   (tSort p.(psort)))
 (sortR : typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd)
   (case_branch_type ci.(ci_ind) md id p' br' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
   (tSort p'.(psort)))
 (ccb : conv_ctx Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
   (Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd)) :
 ∥ convSpec0 typing Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
   (case_branch_type ci.(ci_ind) md id p br (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
   (case_branch_type ci.(ci_ind) md id p' br' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2
   (tSort p.(psort)) ∥.
Proof.
 pose proof (wptelL := weakening_wf_local_eq (wfΣ := wfΣ) (Γ' := case_predicate_context ci.(ci_ind) md id p)
   (typing_wf_local hret) wL (eq_sym (case_branch_length (p := p) cache))).
 pose proof (wptelR := weakening_wf_local_eq (wfΣ := wfΣ) (Γ' := case_predicate_context ci.(ci_ind) md id p')
   (typing_wf_local hret') wR (eq_sym (case_branch_length (p := p') cache'))).
 destruct (case_branch_spine_params (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) wfΣ instances hd (sq ht) (sq hu) (sq walk) (sq cache) (sq cache')
   (sq wL) (sq wR) (sq wptelL) (sq wptelR) (sq sortL) (sq sortR)) as [[ccp hsub]].
 destruct (case_predicate_length (sq wfΣ) (proj1 hd) (sq ht)) as [elenL].
 destruct (case_predicate_length (sq wfΣ) (proj1 hd) (sq hu)) as [elenR].
 exact (sq (case_branch_type_params_conv wfΣ esort (eq_trans elenR (eq_sym elenL)) hd cacheP cacheP' cache wL
   (ccb) ccp hret hret' retConv sortL sortR hsub)).
Qed.

Lemma branches_sound Γ ci md id p p' c c' brsAll brsAll' T U rmd rid
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (ht : typing Σ Γ (tCase ci p c brsAll) T) (hu : typing Σ Γ (tCase ci p' c' brsAll') U)
 (esort : compare_sort Σ Conv p.(psort) p'.(psort))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rmd)
 (one : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (side' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) md id p'.(pindices)
   (case_predicate_context ci.(ci_ind) md id p'))
 (hret : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) (tSort p.(psort)))
 (hret' : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p') p'.(preturn) (tSort p'.(psort)))
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (walk : conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (retConv : convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)  p.(preturn) p'.(preturn)
   (tSort p.(psort)))
 (hwΓ : wf_local Σ Γ) :
 let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
 let ptm' := case_motive (case_predicate_context ci.(ci_ind) md id p') p' in
 forall k ctors brs brs',
 (forall i cd, nth_error ctors i = Some cd -> nth_error id.(ind_ctors) (k + i) = Some cd) ->
 All2i (fun i cdecl br => eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cdecl) ×
   (let brctxty := case_branch_type ci.(ci_ind) md id p br ptm i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) × (typing Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
    typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort p.(psort))))) k ctors brs ->
 All2i (fun i cdecl br => eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cdecl) ×
   (let brctxty := case_branch_type ci.(ci_ind) md id p' br ptm' i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) × (typing Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
    typing Σ (Γ ,,, brctxty.1) brctxty.2 (tSort p'.(psort))))) k ctors brs' ->
 branch_facts (Σ := Σ) (declarations := declarations) (trans_local Γ) ci rmd rid (template_erased_predicate p) k
   (map template_erased_branch brs) (map template_erased_branch brs') ->
 ∥ ∑ typs, conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A) Γ p brs brs' typs ∥.
Proof.
 intros ptm ptm' k ctors brs brs' nth hL. revert brs' nth.
 pose proof side as side0. destruct side0 as [_ _ consistent _ cacheP _ _ _ _ _ _ _].
 pose proof side' as side0'. destruct side0' as [_ _ consistent' _ cacheP' _ _ _ _ _ _ _].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 pose proof (parameters' := template_case_parameters wfΣ declared side').
 induction hL as [|k cd br ctors brs headL tailL ih]; intros brs' nth hR facts; depelim hR.
 - apply sq. exists []. constructor.
 - cbn [map branch_facts] in facts.
   destruct facts as [_ [cdT [fields [rest [nthT [application [body facts]]]]]]].
   destruct (translated_constructor _ _ _ _ _ _ _ _ one nthT) as [cd0 [nth0 ->]].
   pose proof (nthK := nth 0 cd eq_refl). rewrite Nat.add_0_r in nthK.
   rewrite nthK in nth0. injection nth0 as <-.
   assert (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd) by (split; [exact declared|exact nthK]).
   destruct headL as [cache [hwL [hbodyL sortL]]].
   destruct p0 as [cache' [hwR [hbodyR sortR]]].
   cbn [template_erased_branch Ast.bcontext Ast.bbody] in application, body.
   rewrite (template_case_branch_application wfΣ hd side block one cache) in application.
   injection application as <- _.
   cbn zeta in hwL, hbodyL, hwR, hbodyR, sortL, sortR.
   try rewrite case_branch_type_fst in hwL. try rewrite case_branch_type_fst in hbodyL. try rewrite case_branch_type_fst in sortL.
   try rewrite case_branch_type_fst in hwR. try rewrite case_branch_type_fst in hbodyR. try rewrite case_branch_type_fst in sortR.
   change (case_branch_context_gen ci.(ci_ind) md p'.(pparams) p'.(puinst) (forget_types y.(bcontext)) cd)
     with (case_branch_context ci.(ci_ind) md p' (forget_types y.(bcontext)) cd) in hwR, hbodyR, sortR.
   pose proof (wL := hwL). pose proof (wR := hwR).
   rewrite (case_branch_context_eq cache) in hwL, hbodyL.
   rewrite (case_branch_context_eq cache') in hwR, hbodyR.
   pose proof (contexts := reconstructed_branch_context_conversion wfΣ hwΓ hd consistent consistent' instances
     parameters parameters' walk cache cache').
   pose proof (ccb := contexts).
   rewrite (case_branch_context_eq cache), (case_branch_context_eq cache') in contexts.
   pose proof (hbodyRL := context_conversion_typing (wfΣ := wfΣ) contexts hwL hbodyR).
   destruct (branch_types_conv Γ ci md id p p' c c' brsAll brsAll' T U k cd br y hd ht hu esort cacheP cacheP'
     hret hret' instances walk retConv cache cache' wL wR sortL sortR ccb) as [types].
   rewrite (case_branch_context_eq cache) in types.
   assert (bodies : untyped_convertible (Σ := Σ) (Γ ,,, inst_case_branch_context p br) br.(bbody) y.(bbody)).
   { cbn [template_erased_branch Ast.bbody] in body.
     refine (body eq_refl _ _ _ _ eq_refl eq_refl). unfold trans_local, app_context. symmetry. apply map_app. }
   destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison bodies hbodyL hbodyRL
     (PCUICConversionChain.chain_cons (p.(psort); types) (PCUICConversionChain.chain_nil _ _ _))) as [converted].
   destruct (ih _ (fun i cd' e => ltac:(rewrite Nat.add_succ_comm; exact (nth (S i) cd' e))) hR facts) as [[typs tail]].
   apply sq. exists ((case_branch_type ci.(ci_ind) md id p br ptm k cd).2 :: typs).
   constructor; [|exact tail].
   split; [etransitivity; [exact cache|symmetry; exact cache']|exact converted].
Qed.

Definition untyped_case_from_branches : untyped_case_obligations.
Proof.
 constructor. intros Γ ci md id p p' c c' brs brs' T U rmd rid declared ht hu esort block one side side' hbr hbr' hret hret'
   instances walk retConv facts.
 destruct hbr as [_ brsL]. destruct hbr' as [_ brsR].
 pose proof (hwΓ := typing_wf_local hret). apply All_local_env_app_inv in hwΓ. destruct hwΓ as [hwΓ _].
 exact (branches_sound Γ ci md id p p' c c' brs brs' T U rmd rid declared ht hu esort block one side side' hret hret'
   instances walk retConv hwΓ 0 id.(ind_ctors) brs brs' (fun i cd e => e) brsL brsR facts).
Defined.

Theorem untyped_case_sound : untyped_case_soundness (Σ := Σ) (declarations := declarations).
Proof. exact (case_facts_sound untyped_case_from_branches). Qed.
End Assembly.
