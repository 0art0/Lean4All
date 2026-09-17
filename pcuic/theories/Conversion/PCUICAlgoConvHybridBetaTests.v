(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICClosedTyp PCUICWeakeningTyp
  PCUICAlgoConvHybridBeta PCUICAlgoConvHybridReduction PCUICAlgoConvHybrid
  PCUICAlgoConvHybridInjectivity PCUICNormalInjectivity PCUICCumulTyping
  PCUICNormalReduction PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section BetaExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

(** A concrete identity redex: its argument is assigned a different domain,
    and its result is transported to a further type. The domain and result
    conversions may use different sort indices. No injectivity, beta, or
    general soundness hypothesis is needed when the component paths are
    supplied explicitly. *)
Example identity_beta_changes_domain_and_result na A A' C a sA sC :
  lift_typing typing Σ Γ (j_vass na A) ->
  typing Σ Γ A (tSort sA) -> typing Σ Γ C (tSort sC) ->
  typing Σ Γ a A' ->
  cumulSpec0 typing Σ Γ Conv A' A (tSort sA) ->
  cumulSpec0 typing Σ Γ Conv A C (tSort sC) ->
  typing Σ Γ a C *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A (tRel 0)) a) a C.
Proof.
  intros hj hA hC ha cA cC.
  pose proof (All_local_env_snoc (decl := vass na A) (typing_wf_local hA) hj) as wfext.
  assert (hb : typing Σ (Γ ,, vass na A) (tRel 0) (lift0 1 A)).
  { exact (type_Rel Σ _ 0 (vass na A) wfext eq_refl). }
  assert (hLC : typing Σ (Γ ,, vass na A) (lift0 1 C) (tSort sC)).
  { exact (weakening Σ Γ [vass na A] C (tSort sC) wfΣ wfext hC). }
  assert (cLC : cumulSpec0 typing Σ (Γ ,, vass na A) Conv
    (lift0 1 A) (lift0 1 C) (tSort sC)).
  { exact (weakening_cumulSpec0_0 (Γ' := [vass na A]) wfext
      (typing_closed_context hA) cC). }
  pose proof (beta_of_component_paths Γ na A (tRel 0) (lift0 1 A) A' (lift0 1 C) a
    hj hb ha (tcp_cons hA cA (tcp_refl _)) (tcp_cons hLC cLC (tcp_refl _))) as h.
  unfold subst1 in h. rewrite (simpl_subst_k [a] C 0 1 eq_refl) in h.
  rewrite (subst_rel_eq [a] 0 0 a 0 eq_refl eq_refl) lift0_id in h. exact h.
Qed.

(** Two cumulative changes ABOVE the application. Their indices remain
    independent; the proof must use both edges rather than a fixed-sort
    transitivity rule. *)
Example beta_result_crosses_two_sort_indices na A b B a C D sC sD :
  lift_typing typing Σ Γ (j_vass na A) ->
  typing Σ (Γ ,, vass na A) b B -> typing Σ Γ a A ->
  typing Σ Γ C (tSort sC) -> typing Σ Γ D (tSort sD) ->
  cumulSpec0 typing Σ Γ Conv (B {0 := a}) C (tSort sC) ->
  cumulSpec0 typing Σ Γ Conv C D (tSort sD) ->
  typing Σ Γ (b {0 := a}) D *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) (b {0 := a}) D.
Proof.
  intros hj hb ha hC hD cC cD.
  destruct (beta_of_component_paths Γ na A b B A B a
    hj hb ha (tcp_refl _) (tcp_refl _)) as [ht hc].
  pose proof (tcp_cons hC cC (tcp_cons hD cD (tcp_refl _))) as hp.
  split.
  - exact (typing_along_cumul_path _ _ _ _ hp ht).
  - eapply conversion_along_cumul_path; [exact hp|exact hc].
Qed.

(** The assembled beta clause accepts only the original redex typing, plus
    its explicit product-injectivity dependency. Reduct typing is produced,
    not included among the inputs. *)
Example arbitrary_assigned_beta_has_typed_hybrid_step
    (hPi : TypedProductPathInjectivity Σ) na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T ->
  hybrid_red_typed Σ Γ T (tApp (tLambda na A b) a) (b {0 := a}) *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) (b {0 := a}) T.
Proof.
  intro ht. split.
  - exact (hybrid_red_typed_beta hPi _ _ _ _ _ _ ht).
  - exact (beta_obligation_of_product_paths hPi _ _ _ _ _ _ ht).
Qed.
End BetaExamples.

Section CertifiedProductPaths.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}
  {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ)
  (hTest : IrrelevantCaseTestConsistent Σ)
  (gaps : CumulTypingStatement Σ).
Let hUnique : TypeWhnfCertificateUnique Σ :=
  type_whnf_certificate_unique_of_test_consistency hTest.

(** Two changes of the lambda's assigned type, through a type that need not
    be a syntactic product. Each edge has its own sorting universe. The new
    certificate proof supplies product injectivity; raw-step soundness and
    contractum typing are not inputs. Certificate uniqueness is now derived
    from local test consistency and environment well-formedness. Those
    premises and the boundary debt remain explicit. *)
Example beta_through_two_certified_product_edges na0 A0 b B0 na A B Q a sQ sP :
  typing Σ Γ (tLambda na0 A0 b) (tProd na0 A0 B0) ->
  typing Σ Γ Q (tSort sQ) -> typing Σ Γ (tProd na A B) (tSort sP) ->
  cumulSpec0 typing Σ Γ Conv (tProd na0 A0 B0) Q (tSort sQ) ->
  cumulSpec0 typing Σ Γ Conv Q (tProd na A B) (tSort sP) ->
  typing Σ Γ a A ->
  typing Σ Γ (b {0 := a}) (B {0 := a}) *
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na0 A0 b) a) (b {0 := a}) (B {0 := a}).
Proof.
  intros hf hQ hP cQ cP ha.
  eapply (beta_at_assigned_product_typed
    (deep_typed_product_path_injectivity hInj hUnique gaps));
    [exact hP| |exact ha].
  eapply type_Cumul; [|exact hP|exact cP].
  eapply type_Cumul; [exact hf|exact hQ|exact cQ].
Qed.
End CertifiedProductPaths.
