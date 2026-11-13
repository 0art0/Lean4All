From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(** * Completeness of the untyped checker on eta records

    The record head case compares the operands through their projections,
    one field at a time, in the constructor's telescope ([record_walk_complete]).
    The projections' certificates are the arguments' certificates of the
    left operand's record normal form ([args_certificates]). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICWfUniverses PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICContextSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonInduction PCUICNormalComplete
  PCUICNormalReductionComplete.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedRecordSoundness UntypedCompleteness UntypedCompletenessSteps
  UntypedHeadCompleteness.
From MetaRocq.Template Require Ast AstUtils.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
Import TemplateConversionAgreements.TemplateConversionRecordTelescope.
Import PCUICAnnotatedTypingUnique.

Set Default Goal Selector "!".
Module C := TypingCertificates.

Section Record.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .

Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation exec := (orec_returns body).
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

(** Each argument of an arguments certificate has a certificate of its
    own, with a smaller normal form. *)
Lemma args_certificates j (c : C.certified_derivation Σ j) : forall Γ xs Δ nargs,
 j = C.nj_args Γ xs Δ nargs ->
 All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < nf_core_size nargs) xs.
Proof.
 induction c; intros Γ' xs Δ' nargs' shape; try discriminate shape.
 all: repeat match goal with ih : forall _ _ _ _, _ = C.nj_args _ _ _ _ -> _ |- _ =>
   first [specialize (ih _ _ _ _ eq_refl) | clear ih] end.
 all: injection shape as <- <- <- <-.
 - constructor.
 - constructor.
   + eexists _, _, _, _. split; [eassumption|cbn [PCUICNormalCoreSize.nf_core_size]; lia].
   + eapply All_impl; [eassumption|]. intros x (A' & nA' & s' & m & cert & lt).
     exists A', nA', s', m. split; [exact cert|cbn [PCUICNormalCoreSize.nf_core_size]; lia].
 - assumption.
Qed.

(** Walking a telescope: a prefix of identical arguments is skipped, then
    the pairs are compared one at a time, each in the telescope instantiated
    by the pairs before it, as long as they agree. *)
Lemma record_walk_complete bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child) Γ Ξ :
 forall Δ σ σ' pre xs ys,
 wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
 conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ ->
 ctx_inst (typing Σ) Γ (pre ++ xs) (subst_telescope σ 0 Ξ) ->
 ctx_inst (typing Σ) Γ (pre ++ ys) (subst_telescope σ' 0 Ξ) ->
 All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) xs ->
 exists answer, exec (Untyped.all_conv (trans_local Γ) (map trans xs) (map trans ys)) (Some answer) /\
   (∥ conv_ctx_inst (typed_conv (Σ := Σ)) Γ (pre ++ xs) (pre ++ ys) (subst_telescope σ 0 Ξ) ∥ -> answer = true).
Proof.
 induction Ξ as [|[na [b|] T sd] Ξ ihΞ]; intros Δ σ σ' pre xs ys hw hsub typed typed' certs.
 - cbn in typed, typed'. inversion typed; inversion typed'.
   repeat match goal with
     | e : [] = _ ++ _ |- _ => symmetry in e
     | e : _ ++ _ = [] |- _ => apply app_eq_nil in e as [? ?]; subst end.
   exists true. split; [cbn [map Untyped.all_conv]; constructor|reflexivity].
 - rewrite subst_telescope_cons in typed, typed' |- *. cbn [map_decl decl_body decl_type] in typed, typed' |- *.
   inversion typed; subst. inversion typed'; subst.
   cbn [List.rev] in hw. unfold app_context in hw. rewrite <- app_assoc in hw.
   pose proof (hwhead := (All_local_env_app_inv hw).1).
   pose proof (hwΔ := (All_local_env_tip hwhead).1).
   pose proof (hb := unlift_TermTyp (All_local_env_tip hwhead).2).
   pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
   pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
   pose proof (bodies := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hb).
   pose proof (types := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hT).
   cbn [subst0 subst] in types.
   destruct (conv_typing wfΣ _  _ _ _ bodies) as [leftBody rightBody].
   destruct (conv_typing wfΣ _  _ _ _ types) as [_ rightType].
   assert (extended : conv_subslet2 (Σ := Σ) Γ (subst0 σ b :: σ) (subst0 σ' b :: σ')
     (Δ ,, vdef na sd b T) (Δ ,, vdef na sd b T)).
   { econstructor; [exact hsub|exact leftBody|exact (type_Conv _ _ _ _ _ _ rightBody rightType types)|exact bodies]. }
   repeat match goal with h : ctx_inst _ _ _ (subst_telescope [_] 0 (subst_telescope _ 1 Ξ)) |- _ =>
     rewrite telescope_cons_subst in h end.
   destruct (ihΞ (Δ ,, vdef na sd b T) _ _ pre xs ys hw extended ltac:(eassumption) ltac:(eassumption) certs)
     as [answer [graph complete]].
   exists answer. split; [exact graph|].
   intros [walk]. cbn [map_decl decl_body decl_type decl_name decl_sort] in walk.
   depelim walk. rewrite telescope_cons_subst in walk. exact (complete (sq walk)).
 - rewrite subst_telescope_cons in typed, typed' |- *. cbn [map_decl decl_body decl_type] in typed, typed' |- *.
   cbn [List.rev] in hw. unfold app_context in hw. rewrite <- app_assoc in hw.
   pose proof (hwhead := (All_local_env_app_inv hw).1).
   pose proof (hwΔ := (All_local_env_tip hwhead).1).
   pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
   pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
   pose proof (types := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hT).
   cbn [subst0 subst] in types.
   destruct (conv_typing wfΣ _  _ _ _ types) as [leftType rightType].
   destruct pre as [|p pre].
   + (* A compared pair. *)
     destruct xs as [|x xs]; [inversion typed|]. destruct ys as [|y ys]; [inversion typed'|].
     cbn [app] in typed, typed'. inversion typed; subst. inversion typed'; subst.
     match goal with hx : typing Σ Γ x (subst0 σ T), hy : typing Σ Γ y (subst0 σ' T) |- _ =>
       rename hx into tx; rename hy into ty end.
     repeat match goal with h : ctx_inst _ _ _ (subst_telescope [_] 0 (subst_telescope _ 1 Ξ)) |- _ =>
       rewrite telescope_cons_subst in h end.
     depelim certs. match goal with h : ∑ _ _ _ _, _ |- _ => destruct h as (A & nA & s & m & cert & lt) end.
     pose proof (typedA := C.deep_normal_soundness Σ _ _ _ _ _ _ cert).
     pose proof (sortedA := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ cert)).
     pose proof (chA := PCUICConversionChain.chain_trans (typing_unique wfΣ _ _ _ _ typedA tx)
       (PCUICConversionChain.chain_cons (_; types) (PCUICConversionChain.chain_nil _ _ _))).
     destruct (ih (utask_values Γ x y A (subst0 σ' T) s sd m nA cert) lt typedA ty sortedA rightType
       (inl chA)) as [answer [graphC [sound complete']]].
     destruct answer.
     * destruct (untyped_convertible_conversion
         wfΣ hInj hHeads hNorm hComparison (sound eq_refl) typedA ty chA) as [convA].
       pose proof (convT := conversion_retype wfΣ convA tx).
       pose proof (retyped := type_Conv _ _ _ _ _ _ ty leftType (conv_Sym typing Σ _  _ _ _ types)).
       assert (extended : conv_subslet2 (Σ := Σ) Γ (x :: σ) (y :: σ') (Δ ,, vass na sd T) (Δ ,, vass na sd T))
         by (econstructor; [exact hsub|exact tx|exact ty|exact convT]).
       destruct (ihΞ (Δ ,, vass na sd T) _ _ [] xs ys hw extended ltac:(eassumption) ltac:(eassumption) certs)
         as [answer [graph complete]].
       exists answer. split.
       { cbn [map Untyped.all_conv]. unfold Untyped.and_then.
         eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbn beta iota. exact graph. }
       intros [walk]. cbn [map_decl decl_body decl_type decl_name decl_sort] in walk.
       depelim walk. rewrite telescope_cons_subst in walk. exact (complete (sq walk)).
     * exists false. split.
       { cbn [map Untyped.all_conv]. unfold Untyped.and_then.
         eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. constructor. }
       intros [walk]. cbn [map_decl decl_body decl_type decl_name decl_sort] in walk.
       depelim walk.
       match goal with
         | h : typed_conv _ _ _ _ |- _ => destruct h as [convT _]
         | h : (convSpec0 _ _ _  _ _ _ × _) |- _ => destruct h as [convT _] end.
       discriminate (complete' (inl (conversion_join wfΣ convT))).
   + (* An identical pair, skipped. *)
     cbn [app] in typed, typed'. inversion typed; subst. inversion typed'; subst.
     match goal with hx : typing Σ Γ p (subst0 σ T), hy : typing Σ Γ p (subst0 σ' T) |- _ =>
       rename hx into tp; rename hy into tp' end.
     repeat match goal with h : ctx_inst _ _ _ (subst_telescope [_] 0 (subst_telescope _ 1 Ξ)) |- _ =>
       rewrite telescope_cons_subst in h end.
     assert (extended : conv_subslet2 (Σ := Σ) Γ (p :: σ) (p :: σ') (Δ ,, vass na sd T) (Δ ,, vass na sd T))
       by (econstructor; [exact hsub|exact tp|exact tp'|exact (conv_Refl typing Σ _  _ _ tp)]).
     destruct (ihΞ (Δ ,, vass na sd T) _ _ pre xs ys hw extended ltac:(eassumption) ltac:(eassumption) certs)
       as [answer [graph complete]].
     exists answer. split; [exact graph|].
     intros [walk]. cbn [map_decl decl_body decl_type decl_name decl_sort] in walk.
     depelim walk. rewrite telescope_cons_subst in walk. exact (complete (sq walk)).
Qed.

(** ** The record head case *)

(** The left operand's weak head normal form at the inductive is not a
    constructor, cofixpoint or neutral: those exclude record eta. *)
Ltac refute_non_record declared heta :=
 exfalso;
 match goal with
 | e : eta_record ?id = false, h : declared_constructor _ (_, _) _ ?id _ |- _ =>
     destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 h))) as [_ q];
     rewrite q, heta in e; discriminate e
 | e : eta_record ?id = false, h : declared_inductive _ _ _ ?id |- _ =>
     destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (wfΣ := wfΣ) h)) as [_ q];
     rewrite q, heta in e; discriminate e
 | h : forall i u args md id, tInd _ _ _ = tInd i u args -> declared_inductive _ i md id -> eta_record id = false |- _ =>
     rewrite (h _ _ _ _ _ eq_refl declared) in heta; discriminate heta
 end.

(** Two operands at a record type are convertible exactly when their
    projections are, pairwise, after the shared parameters. The left
    operand's fresh certificate at the inductive is a record node whose
    argument certificates bound the projections' forms. *)
Lemma record_complete (i : head_input (Σ := Σ) (declarations := declarations)) ind inst args mdecl idecl rmd rid count npars instance
 (convI : convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) (tInd ind inst args) (tSort i.(hi_s)))
 (sortedI : typing Σ i.(hi_Γ) (tInd ind inst args) (tSort i.(hi_s)))
 (declared : declared_inductive Σ ind mdecl idecl) (heta : eta_record idecl = true)
 (block : trans_minductive_body ind.(inductive_mind) mdecl = Some rmd)
 (one : trans_one_ind_body ind.(inductive_mind) count npars instance idecl = Some rid) :
 head_answer i (Untyped.all_conv (trans_local i.(hi_Γ))
   (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_t)))
   (template_record_projections ind rmd.(Ast.Env.ind_npars) rid.(Ast.Env.ind_projs) (trans i.(hi_u)))).
Proof.
 destruct i as [Γ t u A A2 s s' n n' AT AU nA nA' certT certU t0 cert0 red stop stop' ih left right sorted sorted' comparable sprop nu nu'];
   cbn [hi_Γ hi_t hi_u hi_A hi_s] in *.
 (* Both operands at the inductive. *)
 pose proof (leftI := type_Conv _ _ _ _ _ _ left sortedI convI).
 assert (rightI : typing Σ Γ u (tInd ind inst args)).
 { destruct comparable as [ch|(s0 & s0' & eA & eA2)].
   - exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
       (PCUICConversionChain.chain_cons (_; convI) (PCUICConversionChain.chain_nil _ _ _))) right).
   - exfalso. subst A A2.
     destruct (type_ctor_inj_ind_left hInj Γ  ind inst args (tSort s0) s s s
       ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) sortedI sorted
       (conv_Sym _ _ _  _ _ _ convI)) as [agreement|agreement].
     + destruct agreement as (? & ? & ? & ? & shape & _). discriminate shape.
     + destruct agreement as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & [shape|(? & ? & shape)]);
         discriminate shape. }
 (* The reduced left operand, normalised at the inductive. *)
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t _ s leftI sortedI) as [nI [n2 certF]].
 pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
 pose proof (sizes := normal_form_eqb_size _ _ _
   (comparison_complete_observe wfΣ hNorm hInj happ convI red cert0 certF)).
 unfold C.deep_normal in certF. depelim certF.
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_type _ _ _ _) |- _ =>
   rewrite (sort_sprop_agree wfΣ hInj hNorm Γ _ s _ sortedI (C.deep_type_has_type Σ _ _ _ _ h)) in sprop;
   discriminate sprop end).
 all: try discriminate sprop.
 (* The inductive and the operand are already in weak head normal form. *)
 match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ (tInd _ _ _) _) |- _ =>
   pose proof (eI := whnf_whred_identity wfΣ hNorm hInj ltac:(apply C.dn_whnf_ind) h) end.
 subst.
 match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ t _) |- _ =>
   pose proof (eT := whnf_whred_identity wfΣ hNorm hInj stop h) end.
 subst.
 match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ t _ _ _ _) |- _ => depelim h end.
 all: try refute_prim_type_node.
 all: try refute_non_record declared heta.
 (* The record node. *)
 match goal with hd0 : declared_constructor _ (_, 0) _ _ _ |- _ =>
   destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared)
     (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 hd0))) as [e1 e2]; subst; rename hd0 into hd end.
 match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ =>
   pose proof (certs := args_certificates _ h _ _ _ _ eq_refl) end.
 apply All_app in certs as [_ certs].
 cbn [PCUICNormalCoreSize.nf_core_size] in sizes.
 assert (bounded : All (fun x => ∑ A0 nA0 s0 m, C.deep_normal Σ Γ x m A0 nA0 s0 × nf_core_size m < nf_core_size n)
   (PCUICCumulativitySpec.record_projections ind mdecl idecl inst args t)).
 { eapply All_impl; [exact certs|]. intros x (A0 & nA0 & s0 & m & cx & lt).
   exists A0, nA0, s0, m. split; [exact cx|lia]. }
 destruct (record_eta_walk (sq wfΣ) hd heta (sq leftI)) as [walkT].
 destruct (record_eta_walk (sq wfΣ) hd heta (sq rightI)) as [walkU].
 destruct (record_eta_telescope_wf (sq wfΣ) hd (sq leftI)) as [local].
 destruct (record_walk_complete (nf_core_size n) ih Γ _ [] [] [] args _ _ local (conv_subslet2_nil Γ)
   ltac:(rewrite subst_telescope_empty; exact walkT) ltac:(rewrite subst_telescope_empty; exact walkU) bounded)
   as [answer [graph correct]].
 rewrite subst_telescope_empty in correct.
 rewrite <- (template_record_projections_trans ind mdecl idecl rmd rid inst args t _ _ _ _ block one),
   <- (template_record_projections_trans ind mdecl idecl rmd rid inst args u _ _ _ _ block one).
 exists answer. split; [exact graph|].
 intros [converted]. apply correct.
 exact (record_eta_conversion_walk_inverse (sq wfΣ) hd heta (sq leftI) (sq rightI)
   (sq (conversion_retype wfΣ converted leftI))).
Qed.

(** ** Assembly: the neutral case is the one head case left open *)

Record untyped_neutral_case_obligations := {
 neutral_case : forall (i : head_input (Σ := Σ) (declarations := declarations)) H,
   head_plain (trans i.(hi_t)) (trans i.(hi_u)) = true ->
   convSpec0 typing Σ i.(hi_Γ)  i.(hi_A) H (tSort i.(hi_s)) ->
   typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
   (forall na sA sB A B, H <> tProd na sA sB A B) ->
   (forall ind inst args mdecl idecl, PCUICChainCollapse.lift_core H = tInd ind inst args ->
     declared_inductive Σ ind mdecl idecl -> eta_record idecl = false) ->
   head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u)));
 neutral_movable : forall (i : head_input (Σ := Σ) (declarations := declarations)),
   movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
   exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
     (trans i.(hi_t)) (trans i.(hi_u))) (Some true) }.

Definition head_cases_from_neutral (no : untyped_neutral_case_obligations) :
 untyped_head_case_obligations (Σ := Σ) (declarations := declarations) :=
 {| case_record := fun i ind inst args mdecl idecl rmd rid count npars instance =>
      record_complete i ind inst args mdecl idecl rmd rid count npars instance;
    case_neutral := no.(neutral_case);
    case_movable := no.(neutral_movable) |}.

Definition completeness_from_neutral (no : untyped_neutral_case_obligations) :
 untyped_completeness_obligations (Σ := Σ) (declarations := declarations) :=
 {| obligation_values := fun Γ t u A A' s s' n nA certL earlier left right sorted sorted' comparable =>
      values_complete wfΣ hInj hHeads hNorm hComparison translated
        (head_step_complete wfΣ hInj hHeads hNorm hComparison translated (head_cases_from_neutral no))
        Γ t u A A' s s' n nA certL earlier left right sorted sorted' comparable |}.

(** Completeness of the checker, up to the neutral head case. *)
Theorem untyped_complete_from_neutral (no : untyped_neutral_case_obligations) Γ t u A s
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
 exists answer, hasdef (computational_pfix body (untyped_conv (trans_local Γ) (trans t) (trans u))) (Some answer) /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ  t u A ∥).
Proof. exact (untyped_engine_complete wfΣ hInj hHeads hNorm hComparison (completeness_from_neutral no) Γ t u A s left right sorted). Qed.

End Record.
