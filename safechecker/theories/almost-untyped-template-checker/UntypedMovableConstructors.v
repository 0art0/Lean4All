(* Distributed under the terms of the MIT license. *)
(** * Movable constructor arguments *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICContextSubst PCUICTelescopeType
  PCUICGuardSpecification PCUICWfUniverses PCUICConversionChain PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICAstUtils PCUICEquality.
From MetaRocq.PCUIC.Syntax Require Import PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICIndMovable
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionNodeWalk PCUICSafeConversionElChains
  TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCoreSize.
From MetaRocq.UntypedSafeChecker Require Import UntypedMovableEntries UntypedMovableCompleteness
  UntypedConversion UntypedConversionGraph UntypedSource UntypedCompleteness.
From Stdlib Require Import Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module NW := PCUICSafeConversionNodeWalk.

Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext}.

(** The parameter part of a constructor certificate is itself a certificate
    for the parameter telescope. Fields need not be movable. *)
Lemma movable_deep_args_prefix Γ u : forall tel pre s suffix pars fields n,
 movable_tel pre tel = true -> #|pars| = #|tel| ->
 C.deep_args Σ Γ (pars ++ fields)
   (subst_telescope s 0 (tel ++ suffix)@[u]) n ->
 ∥ ∑ np : normal_form, C.deep_args Σ Γ pars (subst_telescope s 0 tel@[u]) np ∥.
Proof.
 induction tel as [|d tel iter]; intros pre s suffix pars fields n mov len cert.
 - destruct pars; [|discriminate len]. apply sq. exists nfNil. constructor.
 - destruct (NW.movable_cons_inv mov) as [[nolet hm] mov'].
   destruct pars as [|a pars]; [discriminate len|].
   cbn [app] in cert.
   destruct (NW.deep_args_cons_sized _ _ _ _ _ _ _ _ nolet cert)
     as [nh [nr [nA [ty [head [tail small]]]]]].
   destruct (iter _ (a :: s) suffix pars fields nr mov' ltac:(cbn in len; lia) tail)
     as [[np prefix]].
   apply sq. exists (nfCons nh np).
   replace (subst_instance u ((d :: tel) : context))
     with (subst_instance u d :: subst_instance u tel) by reflexivity.
   rewrite subst_telescope_cons.
   destruct d as [na [b|] T sd]; cbn in nolet; [discriminate nolet|].
   cbn [map_decl decl_body decl_type] in *.
   econstructor; [exact ty|exact head|].
   rewrite subst_telescope_cons_subst. exact prefix.
Qed.

End Prefix.

From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingUnique PCUICCtxInst
  PCUICConversionBoundary PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver
  PCUICComputationalNormalSound PCUICFieldRetyping PCUICNormalSoundVariance
  PCUICNormalSound PCUICNormalComplete PCUICNormalReductionComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICConstructorComparison.
From MetaRocq.SafeChecker Require TemplateConversionSplitMovable.
From MetaRocq.UntypedSafeChecker Require Import UntypedCaseCompleteness UntypedRecordCompleteness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Module EC := PCUICSafeConversionElChains.
Module MC := TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.

Section Constructors.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}.
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma movable_all_conv_append Γ' xs : forall ys zs zs' answer,
 #|xs| = #|ys| ->
 orec_returns body (Untyped.all_conv Γ' xs ys) (Some true) ->
 orec_returns body (Untyped.all_conv Γ' zs zs') (Some answer) ->
 orec_returns body (Untyped.all_conv Γ' (xs ++ zs) (ys ++ zs')) (Some answer).
Proof.
 induction xs as [|x xs iter]; intros [|y ys] zs zs' answer len prefix suffix;
   try discriminate len; [exact suffix|].
 cbn [Untyped.all_conv] in prefix.
 destruct (exec_conv_then_inv _ _ _ _ _ prefix) as [b [head [rest short]]].
 destruct b; [|discriminate (short eq_refl)].
 cbn [app Untyped.all_conv]. eapply movable_graph_bind; [exact head|].
 exact (iter ys zs zs' answer ltac:(cbn in len; lia) (rest eq_refl) suffix).
Qed.

(** Common result typing relates the movable parameters by a chain. The
    fields can then be compared in the telescope at the left parameters. *)
Lemma movable_construct_arguments_complete bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ ind k u u' args args' md id cd v A n n'
 (declared : declared_constructor Σ (ind,k) md id cd)
 (variance : ind_var ind md id = Some v)
 (consistent : consistent_instance_ext Σ md.(ind_universes) u)
 (consistent' : consistent_instance_ext Σ md.(ind_universes) u')
 (typedL : typing Σ Γ (tConstruct ind k u args) A)
 (typedR : typing Σ Γ (tConstruct ind k u' args') A)
 (left : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd u)) n)
 (right : C.deep_args Σ Γ args' (List.rev (cstr_telescope ind md cd u')) n')
 (bounds : All (fun x => ∑ T nT so m,
   C.deep_normal Σ Γ x m T nT so × nf_core_size m < bound) args) :
 exists answer,
   orec_returns body (Untyped.all_conv (trans_local Γ) (map trans args) (map trans args')) (Some answer) /\
   (All2 (fun x y => ∑ T, convSpec0 typing Σ Γ x y T)
      (skipn md.(ind_npars) args) (skipn md.(ind_npars) args') -> answer = true).
Proof.
 pose proof (wfΓ := typing_wf_local typedL).
 pose proof (npars := onNpars (on_declared_inductive (proj1 declared)).1).
 pose proof (mov0 := ind_movable_tel ind md id (PCUICChainCollapse.ind_var_movable _ _ _ _ variance).1).
 unfold app_context in mov0. rw List.rev_app_distr in mov0.
 pose proof (movP := MC.movable_tel_app_l _ _ _ mov0).
 pose proof (lenP := MC.movable_tel_assumptions _ _ movP).
 rw context_assumptions_rev List.length_rev in lenP.
 assert (ca : forall w, context_assumptions (List.rev (subst_instance w md.(ind_params))) =
   #|List.rev (subst_instance w md.(ind_params))|).
 { intro w. rw context_assumptions_rev List.length_rev context_assumptions_subst_instance subst_instance_length.
   exact lenP. }
 assert (split_tel : forall w, List.rev (cstr_telescope ind md cd w) =
   List.rev (subst_instance w md.(ind_params)) ++ List.rev (subst_instance w cd.(cstr_args))).
 { intro w. unfold cstr_telescope, app_context. apply List.rev_app_distr. }
 assert (tel : forall w, List.rev (cstr_telescope ind md cd w) =
   subst_telescope [] 0 (subst_instance w (List.rev md.(ind_params) ++ List.rev cd.(cstr_args)))).
 { intro w. rw subst_telescope_empty subst_instance_app -!rev_subst_instance. apply split_tel. }
 destruct (constructor_at_parameterized_family (wfΣ := wfΣ) declared typedL) as [_ [countL famL]].
 destruct (constructor_at_parameterized_family (wfΣ := wfΣ) declared typedR) as [_ [countR famR]].
 pose proof (ctxL := ComputationalSoundness.constructor_telescope_typing wfΣ declared typedL).
 pose proof (ctxR := ComputationalSoundness.constructor_telescope_typing wfΣ declared typedR).
 pose proof (localL := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
 pose proof (sortL := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) wfΓ declared consistent ctxL).
 pose proof (sortR := conv_boundary_cstr_type_sorting (wfΣ := wfΣ) wfΓ declared consistent' ctxR).
 unfold cstr_node_type in sortL, sortR. rw npars in sortL sortR.
 pose proof (nodes := PCUICConversionChain.chain_trans
   (typing_unique wfΣ Γ _ _ _ famL typedL) (typing_unique wfΣ Γ _ _ _ typedR famR)).
 destruct (EC.ind_nodes_goal wfΣ hNorm hInj (proj1 declared) variance sortL sortR nodes) as [_ goal0].
 unfold ind_declared_telescope, app_context in goal0. rw List.rev_app_distr in goal0.
 assert (lenL : #|firstn md.(ind_npars) args| = #|List.rev md.(ind_params)|).
 { rw countL List.length_rev -npars. exact lenP. }
 assert (lenR : #|firstn md.(ind_npars) args'| = #|List.rev md.(ind_params)|).
 { rw countR List.length_rev -npars. exact lenP. }
 pose proof (goalP := MC.args_goal_app_prefix Γ u u' _ _ _ _ _ _ _ _ lenL lenR goal0).
 rw (tel u) -(firstn_skipn md.(ind_npars) args) in left.
 rw (tel u') -(firstn_skipn md.(ind_npars) args') in right.
 destruct (movable_deep_args_prefix Γ u _ _ _ _ _ _ _ movP lenL left) as [[np prefixL]].
 destruct (movable_deep_args_prefix Γ u' _ _ _ _ _ _ _ movP lenR right) as [[np' prefixR]].
 assert (inv : NW.walk_inv (Σ := Σ) Γ [] [] []).
 { intros j l e. destruct j; discriminate e. }
 pose proof (bounds0 := bounds). rw -(firstn_skipn md.(ind_npars) args) in bounds0.
 destruct (All_app bounds0) as [boundsP boundsF].
 destruct (movable_arguments_walk wfΣ hInj hNorm hComparison bound Γ u u'
   (fun pre σ σ' d rest f g nf nA nf' nA' normalL normalR hm movable invariant lower =>
     untyped_movable_entry wfΣ hInj hHeads hNorm hComparison bound ih
       Γ pre σ σ' u u' d rest f g nf nA nf' nA' hm movable invariant normalL normalR lower)
   _ [] [] [] _ _ np np' movP inv prefixL prefixR boundsP) as [b [runP yesP]].
 specialize (yesP (sq goalP)). subst b.
 assert (fields : forall xs, ctx_inst (typing Σ) Γ (firstn md.(ind_npars) args ++ xs)
     (List.rev (cstr_telescope ind md cd u)) ->
   ctx_inst (typing Σ) Γ xs
     (subst_telescope (List.rev (firstn md.(ind_npars) args)) 0 (List.rev cd.(cstr_args))@[u])).
 { intros xs c. rw split_tel in c.
   assert (caL : context_assumptions (List.rev (subst_instance u md.(ind_params))) =
     #|firstn md.(ind_npars) args|).
   { rw ca lenL !List.length_rev subst_instance_length. reflexivity. }
   destruct (ctx_inst_app_split caL c) as [s0 [ms c']].
   rw (make_context_subst_no_let _ _ _ _ (ca u) ms) app_nil_r in c'.
   rw -rev_subst_instance. exact c'. }
 pose proof (ctxL0 := ctxL). rw split_tel in ctxL0.
 destruct (ctx_inst_app_inv ctxL0) as [dom _].
 rw ca !List.length_rev subst_instance_length -lenP npars in dom.
 assert (wfF : wf_local Σ (Γ ,,, md.(ind_params)@[u] ,,, List.rev (List.rev cd.(cstr_args))@[u])).
 { rw -rev_subst_instance List.rev_involutive.
   unfold cstr_telescope in localL. rw app_context_assoc in localL. exact localL. }
 destruct (conv_ctx_inst_subslet (wfΣ := wfΣ) (wf_local_app_l _ _ _ wfF)
   (conv_ctx_inst_refl_typed dom)) as [_ [s0 [s1 [cs0 [cs1 sub]]]]].
 assert (es : forall s2, context_subst (md.(ind_params)@[u]) (firstn md.(ind_npars) args) s2 ->
   s2 = List.rev (firstn md.(ind_npars) args)).
 { intros s2 cs. assert (mk : make_context_subst (List.rev (md.(ind_params)@[u]))
     (firstn md.(ind_npars) args) [] = Some s2).
   { apply make_context_subst_spec_inv. rw List.rev_involutive. exact cs. }
   rw (make_context_subst_no_let _ _ _ _ (ca u) mk) app_nil_r. reflexivity. }
 rw (es _ cs0) (es _ cs1) in sub.
 destruct (construct_field_alignment (sq wfΣ) (sq hInj) (sq hNorm)
   declared (sq typedL) (sq typedR)) as [[_ aligned]].
 pose proof (ctxA := ComputationalSoundness.constructor_telescope_typing wfΣ declared aligned).
 assert (ctxLF : ctx_inst (typing Σ) Γ (skipn md.(ind_npars) args)
   (subst_telescope (List.rev (firstn md.(ind_npars) args)) 0 (List.rev cd.(cstr_args))@[u])).
 { apply fields. rw firstn_skipn. exact ctxL. }
 destruct (telescope_walk wfΣ hInj hHeads hNorm hComparison bound ih Γ [] wfΓ
   (List.rev cd.(cstr_args))@[u] (md.(ind_params)@[u]) _ _ _ _ wfF sub ctxLF (fields _ ctxA) boundsF)
   as [answer [runF yesF]].
 exists answer. split.
 - rw -(firstn_skipn md.(ind_npars) args) -(firstn_skipn md.(ind_npars) args') !map_app.
   eapply movable_all_conv_append; [rw !length_map; lia|exact runP|exact runF].
 - intro pairs. apply yesF.
   eapply All2_impl; [exact pairs|]. intros x y [T converted].
   exists T. cbn [List.length]. rw !lift0_id. exact converted.
Qed.

End Constructors.

(** These certificates are independent of the execution policy. Keeping
    their context separate also keeps policy assumptions out of dependent
    induction on a typing derivation. *)
Section ConstructorCertificates.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}.
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

Lemma movable_ind_type_args_bounds Γ ind u args n s
 (normal : C.deep_type Σ Γ (tInd ind u args) n s) :
 All (fun x => ∑ A nA sx m, C.deep_normal Σ Γ x m A nA sx ×
   nf_core_size m < nf_core_size n) args.
Proof.
 destruct (deep_type_reduction_certificate Σ Γ _ _ _ normal) as [A' [red node]].
 unfold C.deep_red_type in red. depelim red.
 match goal with h : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
   pose proof (whnf_whred_identity wfΣ hNorm hInj (C.dn_whnf_ind Σ Γ ind u args) h) as -> end.
 unfold C.deep_type_whnf in node. depelim node.
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_whne _ _) |- _ =>
   pose proof (whne_not_value_former _ _ h) as bad; discriminate bad end).
 all: match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ =>
   pose proof (certs := args_certificates _ h _ _ _ _ eq_refl) end.
 all: eapply All_impl; [exact certs|]; intros x (A & nA & sx & m & cert & lower);
   exists A, nA, sx, m; split; [exact cert|]; cbn [nf_core_size];
   try match goal with |- context [el_args ?ui ?tel ?ns] =>
     pose proof (PCUICNormalCoreSize.nf_core_size_el_args_le ui tel ns) end; lia.
Qed.

Lemma movable_constructV_args_bounds Γ ind k u args md id cd vr nargs nT sT
 (declared : declared_constructor Σ (ind,k) md id cd)
 (variance : ind_var ind md id = Some vr)
 (normalArgs : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd u)) nargs)
 (normalType : C.deep_type Σ Γ (cstr_node_type ind md cd u args) nT sT) :
 All (fun x => ∑ A nA sx m, C.deep_normal Σ Γ x m A nA sx ×
   nf_core_size m < nf_core_size (nfConstruct ind k (ctor_mask vr u)
     (nfCons (nfEl sT nT) (nf_skipn md.(ind_npars) nargs)))) args.
Proof.
 unfold cstr_node_type in normalType.
 pose proof (paramBounds := movable_ind_type_args_bounds _ _ _ _ _ _ normalType).
 destruct (All_app paramBounds) as [prefixBounds _].
 rw (onNpars (on_declared_inductive (proj1 declared)).1) in prefixBounds.
 destruct (deep_args_skipn Γ md.(ind_npars) _ _ _ normalArgs) as [tel fields].
 pose proof (fieldsBounds := args_certificates _ fields _ _ _ _ eq_refl).
 rw -(firstn_skipn md.(ind_npars) args). apply All_app_inv.
 - eapply All_impl; [exact prefixBounds|]. intros x (A & nA & sx & m & cert & lower).
   exists A, nA, sx, m. split; [exact cert|]. cbn [nf_core_size]. lia.
 - eapply All_impl; [exact fieldsBounds|]. intros x (A & nA & sx & m & cert & lower).
   exists A, nA, sx, m. split; [exact cert|]. cbn [nf_core_size]. lia.
Qed.

Lemma movable_construct_at_ind Γ ind k u args A :
 typing Σ Γ (tConstruct ind k u args) A ->
 ∑ v params, typing Σ Γ (tConstruct ind k u args) (tInd ind v params).
Proof. intro typed. depind typed; try solve [do 2 eexists; eapply type_Construct; eassumption]; eauto. Qed.

Lemma movable_ind_chain_index Γ i u args j u' args' s
 (typed : typing Σ Γ (tInd i u args) (tSort s))
 (chain : Chain Σ Γ (tInd i u args) (tInd j u' args')) : i = j.
Proof.
 destruct (PCUICChainCollapse.chain_ind_collapse wfΣ hNorm hInj typed chain) as [converted|nodes].
 - pose proof (right := (conv_typing wfΣ Γ _ _ _ converted).2).
   destruct (type_ctor_inj_ind_left hInj Γ i u args (tInd j u' args') s s s
     ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_ind) typed right converted)
     as [(v & ps & md & id & shape & rest)|agreement].
   + congruence.
   + destruct agreement as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & [shape|(? & ? & shape)]);
       congruence.
 - destruct nodes as (? & ? & ? & ? & ? & ? & ? & ? & left & right & _).
   congruence.
Qed.

Lemma movable_construct_whnf_args j (normal : C.certified_derivation Σ j) :
 forall Γ ind k u args A n nA s md id cd,
 j = C.nj_normal_whnf Γ (tConstruct ind k u args) n A nA s ->
 declared_constructor Σ (ind,k) md id cd -> eta_record id = false ->
 ∥ ∑ nargs, C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd u)) nargs ∥.
Proof.
 induction normal; intros Γ0 ind0 k0 u0 args0 A0 n0 nA0 s0 md0 id0 cd0 shape declared nonrecord;
   try discriminate shape.
 all: inversion shape; subst; clear shape.
 all: try (match goal with h : typing _ _ (tConstruct _ _ _ _) (tProd _ _ _ _ _) |- _ =>
   exfalso; destruct (movable_construct_at_ind _ _ _ _ _ _ h) as (vI & aI & typedI);
   destruct (annotated_typing_boundary (wfΣ := wfΣ) typedI) as [sI sortedI];
   exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj sortedI
     (typing_unique wfΣ _ _ _ _ typedI h)) end).
 all: try (match goal with h : declared_constructor _ _ _ _ _,
   a : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ =>
   destruct (declared_constructor_inj
     (declared_constructor_to_gen (wfΣ := wfΣ) h)
     (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [em [ei ec]];
   subst md0 id0 cd0;
   apply sq; eexists; exact a end).
 all: try (exfalso; match goal with h : declared_constructor _ _ _ _ _,
   e : eta_record _ = true |- _ =>
   destruct (declared_inductive_inj
     (proj1 (declared_constructor_to_gen (wfΣ := wfΣ) h))
     (proj1 (declared_constructor_to_gen (wfΣ := wfΣ) declared))) as [em ei];
   subst md0 id0; congruence end).
 all: try (exfalso; match goal with h : typing _ _ (tConstruct ?ii ?kk ?uu ?aa) (tInd ?jj ?vv ?bb),
   hd : declared_constructor _ (?jj, _) ?mm ?dd _, er : eta_record ?dd = true |- _ =>
   destruct (movable_construct_at_ind _ _ _ _ _ _ h) as (vI & aI & typedI);
   destruct (annotated_typing_boundary (wfΣ := wfΣ) typedI) as [sI sortedI];
   pose proof (movable_ind_chain_index _ _ _ _ _ _ _ _ sortedI (typing_unique wfΣ _ _ _ _ typedI h)) as eij;
   subst jj;
   destruct (declared_inductive_inj
     (proj1 (declared_constructor_to_gen (wfΣ := wfΣ) hd))
     (proj1 (declared_constructor_to_gen (wfΣ := wfΣ) declared))) as [em ei];
   subst md0 id0; congruence end).
 all: try (exfalso; match goal with e : mkApps (tCoFix _ _) _ = tConstruct _ _ _ _ |- _ =>
   pose proof (f_equal head e) as impossible; rw head_mkApps in impossible; discriminate impossible end).
 all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
   pose proof (neutral_not_value_former wfΣ _ _ _ _ _ h) as impossible; discriminate impossible end).
 all: match goal with ih : forall Γ ind k u args A n nA s md id cd,
   _ = C.nj_normal_whnf Γ (tConstruct ind k u args) n A nA s -> _ |- _ =>
   eapply ih; [reflexivity|exact declared|exact nonrecord] end.
Qed.

Lemma movable_construct_args_normalization Γ ind k u args md id cd A s
 (declared : declared_constructor Σ (ind,k) md id cd)
 (nonrecord : eta_record id = false)
 (typed : typing Σ Γ (tConstruct ind k u args) A)
 (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) :
 ∥ ∑ n, C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd u)) n ∥.
Proof.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typed sorted) as [nA [n normal]].
 unfold C.deep_normal in normal. depelim normal; try discriminate nonproof.
 match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
 match goal with h : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
   pose proof (whnf_whred_identity wfΣ hNorm hInj (C.dn_whnf_construct Σ Γ ind k u args) h) as -> end.
 match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ =>
   exact (movable_construct_whnf_args _ h _ _ _ _ _ _ _ _ _ _ _ _ eq_refl declared nonrecord) end.
Qed.

Lemma movable_construct_eqb_inv ind k inst args m :
 normal_form_eqb Σ (nfConstruct ind k inst args) m = true ->
 ∑ inst' args', (m = nfConstruct ind k inst' args') ×
   (normal_form_eqb Σ inst inst' = true) × (normal_form_eqb Σ args args' = true).
Proof.
 destruct m; cbn; try discriminate. intro equal.
 repeat match goal with h : (_ && _)%bool = true |- _ => apply andb_true_iff in h as [? ?] end.
 match goal with h : eqb ind _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
 match goal with h : eqb k _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
 do 2 eexists. split; [reflexivity|split; assumption].
Qed.

Lemma movable_constructV_positive Γ ind k u args md id cd vr nargs nT sT A nA s Y
 (declared : declared_constructor Σ (ind,k) md id cd)
 (variance : ind_var ind md id = Some vr)
 (normalArgs : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd u)) nargs)
 (certL : C.deep_normal Σ Γ (tConstruct ind k u args)
   (nfConstruct ind k (ctor_mask vr u)
     (nfCons (nfEl sT nT) (nf_skipn md.(ind_npars) nargs))) A nA s)
 (typedR : typing Σ Γ Y A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (normalR : C.whnf Σ Γ Y)
 (converted : convSpec0 typing Σ Γ (tConstruct ind k u args) Y A) :
 ∑ u' args', (Y = tConstruct ind k u' args') ×
   cmp_universe_instance_variance (eq_universe Σ) vr u u' ×
   All2 (fun x y => ∑ T, convSpec0 typing Σ Γ x y T)
     (skipn md.(ind_npars) args) (skipn md.(ind_npars) args').
Proof.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typedR sorted) as [nAR [mR certR]].
 pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
 pose proof (forms := comparison_complete_observe wfΣ hNorm hInj happ
   (conv_Refl _ _ _ _ _ sorted) converted certL certR).
 destruct (movable_construct_eqb_inv _ _ _ _ _ forms) as (instR & formR & em & eqInst & eqArgs).
 subst mR. unfold ctor_mask in eqInst.
 destruct (nf_eqb_cons_nil_shape _ _ _ eqInst) as [maskR [eMaskR eqMask]]. subst instR.
 destruct (nf_eqb_cons_el_shape _ _ _ _ _ eqArgs)
   as [sTR [nTR [fieldsR [eFormR [eqType eqFields]]]]]. subst formR.
 destruct (deep_normal_constructV_certificate Γ Y A nAR s ind k maskR
   (nfCons (nfEl sTR nTR) fieldsR) certR)
   as (uR & argsR & mdR & idR & cdR & vrR & nArgsR & nTypeR & sTypeR & AR &
       reduced & typedCtorR & declaredR & varianceR & maskRshape & fieldsRshape & certArgsR & certTypeR).
 pose proof declared as dg. pose proof declaredR as drg.
 unshelve eapply declared_constructor_to_gen in dg, drg; try exact wfΣ.
 destruct (declared_constructor_inj dg drg) as [emD [eiD ecD]]. subst mdR idR cdR.
 assert (ev : vrR = vr) by congruence. subst vrR.
 injection fieldsRshape as es en ef. subst sTypeR nTypeR fieldsR.
 subst maskR.
 assert (shape : Y = tConstruct ind k uR argsR).
 { unfold C.deep_red_term in reduced. depelim reduced.
   match goal with h : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
     symmetry; exact (whnf_whred_identity wfΣ hNorm hInj normalR h) end. }
 exists uR, argsR. split; [exact shape|]. split.
 - pose proof (typedL := C.normal_derivation_typing Σ _ certL). cbn in typedL.
   destruct (typing_construct_origin typedL ind k u args eq_refl) as [mdL [idL [cdL [declaredL consistentL]]]].
   pose proof declaredL as dlg. unshelve eapply declared_constructor_to_gen in dlg; try exact wfΣ.
   destruct (declared_constructor_inj dg dlg) as [emD [eiD ecD]]. subst mdL idL cdL.
   destruct (ind_var_some _ _ _ _ variance) as [mov var].
   exact (masked_instance_eqb_cmp vr u uR
     (declared_variance_length ind u vr md id (proj1 declared) var consistentL) eqMask).
 - destruct (deep_args_skipn Γ md.(ind_npars) _ _ _ normalArgs) as [telL fieldsL].
   destruct (deep_args_skipn Γ md.(ind_npars) _ _ _ certArgsR) as [telR fieldsRight].
   pose proof (pairs := deep_args_sound_pairwise Σ _ _ _ _ _ _ _ _ fieldsL fieldsRight eqFields
     (normal_derivation_comparison_sound wfΣ hNorm hInj _ fieldsL)).
   pose proof (ctxL := C.normal_derivation_typing Σ _ fieldsL). cbn in ctxL.
   pose proof (typedFields := ctx_inst_typed _ _ _ ctxL).
   eapply All2_impl; [exact (All2_All_mix_left typedFields pairs)|].
   intros a b [[T typed] pair]. exists T.
   exact (normal_sound_arg_pair_sound _ _ _ _ _ (normal_ctx_bridge_refl (typing_wf_local typedR)) pair typed).
Qed.

End ConstructorCertificates.
