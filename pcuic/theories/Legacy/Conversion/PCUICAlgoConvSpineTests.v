(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICValidity PCUICWfUniverses
  PCUICConvCheck PCUICConvCheckSound PCUICRecordEta PCUICAlgoConvRecord
  PCUICAlgoConv PCUICAlgoConvComplete PCUICNormal
  PCUICChainProdInj PCUICConvStatements PCUICSortRelevance
  PCUICIotaTyping PCUICOpenStatementsCore PCUICInjectivity PCUICNormalRecord
  PCUICCumulTypingCore PCUICValidityProj PCUICNormalSound PCUICTypeJoin PCUICNormalComplete
  PCUICCoFixCaseTyping PCUICBoundedIota PCUICSortedInjectivity
  PCUICAlgoConvCompleteness PCUICCumulTyping PCUICAlgoConvInversion
  PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Closing the cofix-case endpoint must not depend on endpoint typing,
    Property 1, or any of the other outstanding endpoint obligations. *)
Example cofix_case_rhs_without_endpoint_typing :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepNormalizationIn Σ -> ind_telescope_let_free Σ ->
    CoFixCaseRhsStatement Σ.
Proof. exact @cofix_case_rhs_typing. Qed.

(** The public endpoint and soundness proofs expose the remaining premises. *)
(** Endpoint typing no longer asks for the cofix-under-case reduct's typing:
    [cumul_cofix_case] carries it, so the obligation sits at the sites that
    BUILD the rule, and this statement records that it is gone from here. *)
Example endpoint_typing_without_normalization :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
    SortedTypeCtorInjStatement Σ -> SortCoherence Σ ->
    @IndParamsStatement cf Σ ->
    CumulTypingStatement Σ.
Proof. exact @cumul_typing. Qed.

Example soundness_without_normalization :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepTypeCtorInjStatement Σ ->
    ind_telescope_let_free Σ -> ctor_args_let_free Σ ->
    SortCoherence Σ -> @IndParamsStatement cf Σ -> CoFixCaseRhsStatement Σ ->
    forall Γ pb t u A, conv_check Σ Γ pb t u A ->
      cumulSpec0 typing Σ Γ pb t u A.
Proof. exact @sound_closed_of_residues. Qed.

Section LetSpines.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

Local Lemma alias_substitution T : (tRel 0) {0 := T} = T.
Proof. cbn. apply lift0_id. Qed.

(** A type alias for a product is traversed before its first argument.
    The zeta comparison is constructed from typing, rather than postulated
    as a soundness oracle. The resulting spine is consumed by application
    congruence, as in inductive and constructor comparison. *)
Example leading_type_alias_application nl na A B s f g a a' :
  lift_typing typing Σ Γ (j_vdef nl (tProd na A B) (tSort s)) ->
  typing Σ Γ (tProd na A B) (tSort s) ->
  typing Σ Γ f (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) ->
  typing Σ Γ a A -> cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv f g
    (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) ->
  cumulSpec0 typing Σ Γ Conv (tApp f a) (tApp g a') (B {0 := a}).
Proof.
  intros hj hP hf ha ca cfg.
  pose proof (All_local_env_snoc (decl := vdef nl (tProd na A B) (tSort s))
    (typing_wf_local hP) hj) as wfext.
  assert (hU : typing Σ (Γ ,, vdef nl (tProd na A B) (tSort s)) (tRel 0) (tSort s)).
  { exact (type_Rel Σ _ 0 _ wfext eq_refl). }
  assert (sp : prod_telescope (Σ := Σ) Γ
    (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) [a] [A] (B {0 := a})).
  { eapply pt_letin; [exact hj|exact hU|]. rw alias_substitution. apply pt_prod, pt_nil. }
  assert (hs : conv_spine (fun Δ t u T => cumulSpec0 typing Σ Δ Conv t u T)
    (typing Σ) Γ (tLetIn nl (tProd na A B) (tSort s) (tRel 0)) [a] [a'] (B {0 := a})).
  { eapply prod_telescope_conv_spine; [exact sp|exact hf| |].
    - constructor; [intro; exact ha|constructor].
    - constructor; [exact ca|constructor]. }
  exact (cumul_spine_App hs f g cfg).
Qed.

(** A let after one argument still consumes zero arguments. The substituted
    codomain exposes a type alias whose body depends on the let variable. *)
Example intermediate_type_alias_spine n0 A0 nl na A B s0 s a0 a0' a a' :
  typing Σ Γ (tProd n0 A0
    (lift0 1 (tLetIn nl (tProd na A B) (tSort s) (tRel 0)))) (tSort s0) ->
  lift_typing typing Σ Γ (j_vdef nl (tProd na A B) (tSort s)) ->
  typing Σ Γ (tProd na A B) (tSort s) ->
  cumulSpec0 typing Σ Γ Conv a0 a0' A0 ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  conv_spine (fun Δ t u T => cumulSpec0 typing Σ Δ Conv t u T) (typing Σ) Γ
    (tProd n0 A0 (lift0 1 (tLetIn nl (tProd na A B) (tSort s) (tRel 0))))
    [a0; a] [a0'; a'] (B {0 := a}).
Proof.
  intros hP0 hj hP ca0 ca.
  eapply cs_cons; [exact hP0|exact ca0|].
  unfold subst1. rw (simpl_subst_k [a0] _ 0 1 eq_refl).
  pose proof (All_local_env_snoc (decl := vdef nl (tProd na A B) (tSort s))
    (typing_wf_local hP) hj) as wfext.
  assert (hU : typing Σ (Γ ,, vdef nl (tProd na A B) (tSort s)) (tRel 0) (tSort s)).
  { exact (type_Rel Σ _ 0 _ wfext eq_refl). }
  eapply cs_let with (s := s).
  - exact (type_LetIn_sort hj hU).
  - rw alias_substitution. exact hP.
  - rw alias_substitution. eapply cs_cons; [exact hP|exact ca|apply cs_nil].
Qed.

(** A trailing let needs no argument comparison or normalization oracle. *)
Example trailing_type_alias_spine nl s :
  wf_local Σ Γ -> wf_sort Σ s ->
  lift_typing typing Σ Γ (j_vdef nl (tSort s) (tSort (Sort.super s))) ->
  conv_spine (fun Δ t u T => conv_check Σ Δ Conv t u T) (typing Σ) Γ
    (tLetIn nl (tSort s) (tSort (Sort.super s)) (tRel 0)) [] [] (tSort s).
Proof.
  intros wfΓ ws hj.
  pose proof (All_local_env_snoc (decl := vdef nl (tSort s) (tSort (Sort.super s)))
    wfΓ hj) as wfext.
  eapply spine_let with (s := Sort.super s); [exact hj| |apply cs_nil].
  exact (type_Rel Σ _ 0 _ wfext eq_refl).
Qed.
End LetSpines.

(** Record field telescopes follow from declarations and the supplied
    parameter telescope. No normalization witness or assumption is needed. *)
Example record_projection_telescope_without_normalization :
    forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> PCUICTypeJoin.ind_telescope_let_free Σ ->
    PCUICAlgoConvCompleteness.ctor_args_let_free Σ ->
    @record_proj_telescope cf Σ.
Proof. exact @deep_record_proj_telescope. Qed.

(** These interfaces deliberately quantify no normalization assumption. The
    boundary is separate from Property 1 and is used only to type the entries
    of the specification spine supplied by injectivity. *)
Example inductive_parameters_without_normalization :
    forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> TypeCtorInjStatement Σ -> CumulTypingStatement Σ ->
    @IndParamsStatement cf Σ.
Proof. exact @ind_params_subslet_of_property_one. Qed.

Example record_parameters_without_normalization :
    forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> TypeCtorInjStatement Σ -> CumulTypingStatement Σ ->
    PCUICTypeJoin.ind_params_let_free Σ -> @ctor_param_telescope cf Σ.
Proof. exact @ctor_param_telescope_of_property_one. Qed.

(** Assigned types can contain arbitrary conversion steps. The zeta proof
    follows those steps without asking that the assigned type normalize. *)
Example zeta_at_assigned_type_without_normalization
    {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
    Γ na b A body T :
  typing Σ Γ (tLetIn na b A body) T ->
  cumulSpec0 typing Σ Γ Conv (tLetIn na b A body) (body {0 := b}) T.
Proof. intro h. exact (cumulSpec_zeta_at_type Γ _ _ h _ _ _ _ eq_refl). Qed.

(** Product injectivity is a direct consequence of Property 1. Even its
    presentation as two one-edge chains needs no normalization, algorithmic
    conversion, endpoint-typing theorem, or global well-formedness premise.
    This is distinct from inversion along an arbitrary heterogeneous chain. *)
Example product_conversion_chains_from_property_one
    {cf : checker_flags} {Σ : global_env_ext}
    (hInj : TypeCtorInjStatement Σ)
    Γ na na' A A' B B' s s' S :
    typing Σ Γ (tProd na A B) (tSort s) ->
    typing Σ Γ (tProd na' A' B') (tSort s') ->
    cumulSpec0 typing Σ Γ Conv (tProd na A B) (tProd na' A' B') (tSort S) ->
    Chain Σ Γ A' A * Chain Σ (Γ ,, vass na A) B B'.
Proof.
  intros hP hP' hc.
  destruct (inj_tProd hInj hP hP' hc) as [_ [[sA hA] [sB hB]]].
  split.
  - eapply chain_cons; [exists sA; now apply cumul_Sym|apply chain_nil].
  - eapply chain_cons; [exists sB; exact hB|apply chain_nil].
Qed.

Example sort_injectivity_from_property_one
    {cf : checker_flags} {Σ : global_env_ext}
    (hInj : TypeCtorInjStatement Σ)
    Γ pb a b s s' S :
    typing Σ Γ (tSort a) (tSort s) ->
    typing Σ Γ (tSort b) (tSort s') ->
    cumulSpec0 typing Σ Γ pb (tSort a) (tSort b) (tSort S) ->
    compare_sort Σ pb a b.
Proof. exact (inj_tSort hInj). Qed.

Example product_inductive_no_confusion_from_property_one
    {cf : checker_flags} {Σ : global_env_ext}
    (hInj : TypeCtorInjStatement Σ)
    Γ pb na A B i u args s s' S :
    typing Σ Γ (tProd na A B) (tSort s) ->
    typing Σ Γ (mkApps (tInd i u) args) (tSort s') ->
    cumulSpec0 typing Σ Γ pb (tProd na A B) (mkApps (tInd i u) args) (tSort S) ->
    False.
Proof. exact (no_conf_prod_ind hInj). Qed.

(** The relevant-iota substitution proof must not silently acquire endpoint
    typing through a Section hypothesis. This checks its composition with the
    RHS typing lemma, including construction of the sorted telescope proof.
    The legacy conversion and reduction premises are still explicit: this is
    not yet an independent proof of the endpoint-typing obligation. *)
Example relevant_iota_from_conversion_facts_interface
    {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
    (hO8Ty : SpecImpliesAlgoTypeStatement Σ)
    (hO3 : AlgoImpliesSpecCheckStatement Σ)
    (hSort : @no_sort_at_sProp cf Σ)
    (hRelExcl : PCUICWeakHead.relevance_exclusive Σ)
    (hO2 : Whred1CumulSpecAtStatement Σ)
    (hSR : forall Γ t v A, typing Σ Γ t A ->
      PCUICWeakHead.whred1 Σ Γ t v -> typing Σ Γ v A)
    (hIndLF : forall ind mdecl idecl,
      declared_inductive Σ ind mdecl idecl ->
      assumption_context (ind_params mdecl ,,, ind_indices idecl)) :
    IotaRhsStatement Σ.
Proof.
  exact (@iota_rhs_typing cf Σ wfΣ
    (@branch_spine_subst_of cf Σ wfΣ hO8Ty hO3 hSort hRelExcl
      (@telescope_chain_app_sorted_of_letin cf Σ wfΣ
        hO8Ty hO3 hSort hRelExcl) hO2 hSR hIndLF)).
Qed.

(** State the index obligation through endpoint typing. *)
Example relevant_iota_from_endpoint_typing_interface
    {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
    (hSorts : SortCoherence Σ)
    (hgaps : CumulTypingStatement Σ)
    (hInjS : SortedTypeCtorInjStatement Σ)
    (hIndLF : ind_telescope_let_free Σ)
    (hCtorLF : ctor_args_let_free Σ) :
    IotaRhsStatement Σ.
Proof.
  exact (@iota_rhs_typing cf Σ wfΣ
    (@branch_spine_subst_of_endpoint cf Σ wfΣ hSorts hInjS hIndLF hCtorLF
       hgaps)).
Qed.

(** Coherence is explicitly quantified: these interfaces verify that the
    direct proofs use neither normalization nor algorithmic conversion.
    They do not claim to derive coherence from Property 1. *)
Example product_chain_injectivity_with_sort_coherence :
  forall (cf : checker_flags) (Σ : global_env_ext),
  wf Σ -> CumulTypingStatement Σ -> SortCoherence Σ -> TypeCtorInjStatement Σ ->
  PCUICTelescopeChain.chain_tProd_inj Σ.
Proof. exact @chain_tProd_inj_of_sort_coherence. Qed.

Example product_paths_with_sort_coherence :
  forall (cf : checker_flags) (Σ : global_env_ext),
  wf Σ -> CumulTypingStatement Σ -> SortCoherence Σ -> TypeCtorInjStatement Σ ->
  PCUICTelescopeChain.TypedProductPathInjectivity Σ.
Proof. exact @typed_product_paths_of_sort_coherence. Qed.

Example type_agreement_with_sort_coherence :
  forall (cf : checker_flags) (Σ : global_env_ext),
  wf Σ -> CumulTypingStatement Σ -> SortCoherence Σ -> TypeCtorInjStatement Σ ->
  ind_telescope_let_free Σ -> DeepTypeAgree Σ.
Proof. exact @type_agreement_of_sort_coherence. Qed.

(** The middle term has no normality premise; the two edges may have
    different sort indices. *)
Example product_chain_arbitrary_middle
    {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
    (boundary : CumulTypingStatement Σ) (coherence : SortCoherence Σ)
    (hInj : TypeCtorInjStatement Σ)
    Γ na A B na' A' B' X s s' S1 S2 :
  typing Σ Γ (tProd na A B) (tSort s) ->
  typing Σ Γ (tProd na' A' B') (tSort s') ->
  cumulSpec0 typing Σ Γ Conv (tProd na A B) X (tSort S1) ->
  cumulSpec0 typing Σ Γ Conv X (tProd na' A' B') (tSort S2) ->
  Chain Σ Γ A' A * Chain Σ (Γ ,, vass na A) B B'.
Proof.
  intros hP hP' h1 h2.
  exact (chain_tProd_inj_of_sort_coherence boundary coherence hInj
    Γ na A B na' A' B' s s' hP hP'
    (chain_cons (S1; h1) (chain_cons (S2; h2) (chain_nil Σ Γ _)))).
Qed.

(** Retyping consumes a join as a path, without requiring either sort
    coherence or a single comparison between its endpoints. Keep the full
    signature explicit to detect accidental normalization dependencies. *)
Example retyping_from_join_without_sort_coherence :
  forall (cf : checker_flags) (Σ : global_env_ext),
  wf Σ -> CumulTypingStatement Σ -> type_join Σ ->
  forall Γ pb t u A C,
    typing Σ Γ t A -> cumulSpec0 typing Σ Γ pb t u C ->
    cumulSpec0 typing Σ Γ pb t u A.
Proof. exact @conversion_retype_of_join. Qed.

(** The adjacent type changes can live at unrelated sorts. Transport the
    term comparison twice instead of composing the type comparisons. *)
Example retyping_across_independently_sorted_edges
    {cf : checker_flags} {Σ : global_env_ext}
    Γ pb t u A B C sB sC :
  cumulSpec0 typing Σ Γ pb t u A ->
  typing Σ Γ B (tSort sB) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort sB) ->
  typing Σ Γ C (tSort sC) ->
  cumulSpec0 typing Σ Γ Conv B C (tSort sC) ->
  cumulSpec0 typing Σ Γ pb t u C.
Proof.
  intros hc hB cAB hC cBC.
  exact (conversion_along_cumul_path _ _ _ _ _ _
    (tcp_cons hB cAB (tcp_cons hC cBC (tcp_refl _))) hc).
Qed.
