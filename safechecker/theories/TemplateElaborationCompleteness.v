(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Conversion agreement for executable annotation recovery

    The reference judgment is [annotation_derivation]. Its reconstructions
    need not have identical annotations or inferred types: casts can change
    the assigned type, and product exposure can choose convertible caches.
    These lemmas compare reconstructions using PCUIC conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICConversionChain
  PCUICConversionBoundary PCUICWfUniverses PCUICEquality PCUICGlobalEnv PCUICCtxInst PCUICSize.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  PCUICSafeConversionView.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section AssignmentAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The principal reader succeeds and its result is convertible to any
    assigned type. In particular this covers the cast-removal rule. *)
Lemma principal_type_conversion {Γ t A} (typed : typing Σ Γ t A) :
  {P & (principal_type Σ Γ t = Some P) *
    {s & cumulSpec0 typing Σ Γ Conv A P (tSort s)}}.
Proof.
  destruct (principal_type_complete wfΣ typed) as [P [found principal]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  exists P. split; [exact found|]. exists s.
  exact (chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t A P typed principal) sorted).
Qed.

(** A second reconstruction's assigned type agrees with the reference
    assigned type whenever their subjects agree. *)
Lemma reconstructed_type_conversion {Γ t t' A A'}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t' A') :
  {s & cumulSpec0 typing Σ Γ Conv A A' (tSort s)}.
Proof.
  pose proof (endpoints := cumul_typing wfΣ Γ Conv t t' A subjects).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) endpoints.1) as [s sorted].
  exists s. exact (chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t' A A' endpoints.2 assigned) sorted).
Qed.

Lemma reconstructed_subject_retype {Γ t t' A B}
    (subjects : cumulSpec0 typing Σ Γ Conv t t' A)
    (assigned : typing Σ Γ t B) : cumulSpec0 typing Σ Γ Conv t t' B.
Proof.
  pose proof (old_assigned := (cumul_typing wfΣ Γ Conv t t' A subjects).1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old_assigned) as [s sorted].
  pose proof (types := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ Γ t A B old_assigned assigned) sorted).
  eapply cumul_Cumul; [exact subjects| |exact types].
  exact (cumul_typing wfΣ Γ Conv A B (tSort s) types).2.
Qed.
End AssignmentAgreement.

Section ApplicationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ).

(** Product injectivity recovers every cache comparison needed by application
    congruence from the two typings of the reconstructed function. *)
Lemma reconstructed_application_conversion
    {Γ na na' sA sA' sB sB' A A' B B' f f' a a'}
    (heads : cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B))
    (arguments : cumulSpec0 typing Σ Γ Conv a a' A)
    (new_head : typing Σ Γ f' (tProd na' sA' sB' A' B')) :
  cumulSpec0 typing Σ Γ Conv
    (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') (subst0 [a] B).
Proof.
  pose proof (old_head := (cumul_typing wfΣ Γ Conv f f'
    (tProd na sA sB A B) heads).1).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old_head) as [s old_product].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) new_head) as [s' new_product].
  destruct (reconstructed_type_conversion wfΣ heads new_head) as [r products].
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
    s s' r old_product new_product products)
    as [names [domains [wf_domains [codomains [wf_codomains [domain_types codomain_types]]]]]].
  eapply cumul_App; try eassumption.
  exact (annotated_prod_decl old_product).
Qed.
End ApplicationAgreement.

Section ContextAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A related domain extends context conversion. The right-hand typing
    decoration is obtained from conversion itself. *)
Lemma reconstruction_context_assumption {Γ Γ' na na' s s' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vass na s A) (Γ' ,, vass na' s' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vass; [exact names|exact sorts|].
  split; [exact domains|exact (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2].
Qed.

Lemma reconstruction_context_definition {Γ Γ' na na' s s' b b' A A'}
    (contexts : conv_ctx Σ Γ Γ') (names : eq_binder_annot na na')
    (sorts : compare_sort Σ Conv s s')
    (values : cumulSpec0 typing Σ Γ Conv b b' A)
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s)) :
  conv_ctx Σ (Γ ,, vdef na s b A) (Γ' ,, vdef na' s' b' A').
Proof.
  constructor; [exact contexts|].
  apply all_decls_alpha_vdef; [exact names|exact sorts| |].
  - split; [exact values|exact (cumul_typing wfΣ Γ Conv b b' A values).2].
  - split; [exact domains|exact (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2].
Qed.
End ContextAgreement.

Section BinderAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The two reconstructed domains determine convertible binder sorts and
    therefore the same relevance. *)
Lemma reconstructed_domain_sort {Γ A A' s s'}
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s))
    (sorted : typing Σ Γ A' (tSort s')) : compare_sort Σ Conv s s'.
Proof.
  exact (sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ Γ Conv A A' (tSort s) domains).2 sorted).
Qed.

Lemma reconstructed_domain_relevance {Γ A A' s s' r}
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort s))
    (sorted : typing Σ Γ A' (tSort s')) (relevance : isSortRel s r) :
  isSortRel s' r.
Proof.
  change (relevance_of_sort s' = r).
  change (relevance_of_sort s = r) in relevance.
  rw -(PCUICConversionBoundary.compare_sort_relevance
    (reconstructed_domain_sort domains sorted)). exact relevance.
Qed.

(** The body is searched in the recovered domain context, while the reference
    derivation uses its original domain context. *)
Lemma recovered_assumption_context {Γ Γ' na A A' s s'}
    (contexts : conv_ctx Σ Γ' Γ)
    (domains : cumulSpec0 typing Σ Γ' Conv A A' (tSort s))
    (sorted : typing Σ Γ' A' (tSort s')) :
  conv_ctx Σ (Γ' ,, vass na s' A') (Γ ,, vass na s A).
Proof.
  pose proof (sorts := reconstructed_domain_sort domains sorted).
  pose proof (reverse := cumul_Sym typing Σ Γ' Conv A A' (tSort s) domains).
  eapply reconstruction_context_assumption; [exact wfΣ|exact contexts|reflexivity| |].
  - now symmetry.
  - exact (retype_conv_at_sorts wfΣ
      (cumul_typing wfΣ Γ' Conv A A' (tSort s) domains).2 sorted Conv A' A reverse).
Qed.

Lemma reconstructed_product_conversion
    {Γ na sA sA' sB sB' A A' B B'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort sA))
    (new_codom : typing Σ (Γ ,, vass na sA' A') B' (tSort sB'))
    (codomains : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB)) :
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na sA' sB' A' B') (tSort (Sort.sort_of_product sA sB)).
Proof.
  pose proof (sorts := reconstructed_domain_sort domains new_domain).
  pose proof (old_decl := recovered_assumption old_domain relevance).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_abs wfΓ old_decl).
  pose proof (contexts := reconstruction_context_assumption wfΣ
    (cumul_ctx_pb_refl wfΓ) (eq_binder_annot_refl na) sorts domains).
  pose proof (new_codom_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_codom).
  pose proof (codom_sorts := reconstructed_domain_sort codomains new_codom_old).
  eapply cumul_Prod; try eassumption; try reflexivity.
  - exact (typing_wf_sort wfΣ new_domain).
  - exact (typing_wf_sort wfΣ new_codom).
Qed.

(** Body agreement supplies the comparison of the stored codomain. Thus
    lambda reconstruction requires no separate codomain agreement hypothesis. *)
Lemma reconstructed_lambda_conversion
    {Γ na sA sA' sB sB' A A' B B' b b'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort sA))
    (old_codom : typing Σ (Γ ,, vass na sA A) B (tSort sB) )
    (new_codom : typing Σ (Γ ,, vass na sA' A') B' (tSort sB'))
    (bodies : cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv b b' B)
    (new_body : typing Σ (Γ ,, vass na sA' A') b' B') :
  cumulSpec0 typing Σ Γ Conv
    (tLambda na sA sB A B b) (tLambda na sA' sB' A' B' b')
    (tProd na sA sB A B).
Proof.
  pose proof (sorts := reconstructed_domain_sort domains new_domain).
  pose proof (old_decl := recovered_assumption old_domain relevance).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_abs wfΓ old_decl).
  pose proof (contexts := reconstruction_context_assumption wfΣ
    (cumul_ctx_pb_refl wfΓ) (eq_binder_annot_refl na) sorts domains).
  pose proof (new_body_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_body).
  pose proof (new_codom_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_codom).
  pose proof (codomains := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ _ b' B B'
      (cumul_typing wfΣ _ Conv b b' B bodies).2 new_body_old) old_codom).
  pose proof (codom_sorts := reconstructed_domain_sort codomains new_codom_old).
  eapply cumul_Lambda; try eassumption; try reflexivity.
  - exact (typing_wf_sort wfΣ new_domain).
  - exact (typing_wf_sort wfΣ new_codom).
Qed.
End BinderAgreement.

Section DefinitionAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma recovered_definition_context {Γ Γ' na A A' b b' s s'}
    (contexts : conv_ctx Σ Γ' Γ)
    (domains : cumulSpec0 typing Σ Γ' Conv A A' (tSort s))
    (values : cumulSpec0 typing Σ Γ' Conv b b' A)
    (sorted : typing Σ Γ' A' (tSort s')) :
  conv_ctx Σ (Γ' ,, vdef na s' b' A') (Γ ,, vdef na s b A).
Proof.
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm domains sorted).
  pose proof (reverse_types := cumul_Sym typing Σ Γ' Conv A A' (tSort s) domains).
  pose proof (reverse_values := cumul_Sym typing Σ Γ' Conv b b' A values).
  eapply reconstruction_context_definition; [exact wfΣ|exact contexts|reflexivity| | |].
  - now symmetry.
  - eapply cumul_Cumul; [exact reverse_values| |exact domains].
    exact (cumul_typing wfΣ Γ' Conv A A' (tSort s) domains).2.
  - exact (retype_conv_at_sorts wfΣ
      (cumul_typing wfΣ Γ' Conv A A' (tSort s) domains).2 sorted Conv A' A reverse_types).
Qed.

Lemma reconstructed_let_conversion
    {Γ na sA sA' sB A A' B B' value value' body body'}
    (old_domain : typing Σ Γ A (tSort sA))
    (new_domain : typing Σ Γ A' (tSort sA'))
    (relevance : isSortRel sA na.(binder_relevance))
    (domains : cumulSpec0 typing Σ Γ Conv A A' (tSort sA))
    (values : cumulSpec0 typing Σ Γ Conv value value' A)
    (old_codom : typing Σ (Γ ,, vdef na sA value A) B (tSort sB) )
    (bodies : cumulSpec0 typing Σ (Γ ,, vdef na sA value A) Conv body body' B)
    (new_body : typing Σ (Γ ,, vdef na sA' value' A') body' B') :
  cumulSpec0 typing Σ Γ Conv
    (tLetIn na sA value A body B) (tLetIn na sA' value' A' body' B') (subst0 [value] B).
Proof.
  pose proof (sorts := reconstructed_domain_sort wfΣ hInj hNorm domains new_domain).
  pose proof (old_value := (cumul_typing wfΣ Γ Conv value value' A values).1).
  pose proof (old_decl := recovered_definition old_domain relevance old_value).
  pose proof (wfΓ := typing_wf_local old_domain).
  pose proof (wf_old := localenv_cons_def wfΓ old_decl).
  pose proof (contexts := reconstruction_context_definition wfΣ
    (cumul_ctx_pb_refl wfΓ) (eq_binder_annot_refl na) sorts values domains).
  pose proof (new_body_old := context_conversion_typing (wfΣ := wfΣ) contexts wf_old new_body).
  pose proof (codomains := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ _ body' B B'
      (cumul_typing wfΣ _ Conv body body' B bodies).2 new_body_old) old_codom).
  eapply cumul_LetIn; try eassumption; try reflexivity.
  exact (typing_wf_sort wfΣ new_domain).
Qed.
End DefinitionAgreement.

Section SearchAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

(** The exposure keeps the subject it was given.  This one is a computation
    on the answer, not an argument about it, so it stays data. *)
Lemma expose_product_retains_subject {Γ raw}
    (inferred : inferred_term (Σ := Σ) Γ raw) (result : product_term (Σ := Σ) Γ raw)
    (found : expose_product (sq wfΣ) (sq hInj) normalize head_fuel inferred
      = Some result) :
  result.π1 = inferred.π1.
Proof.
  unfold expose_product in found.
  destruct (expose_product_head (sq wfΣ) (sq hInj) normalize head_fuel inferred)
    as [product|] eqn:head_exposed; [|discriminate found].
  change (Some (normalize_product_caches (sq wfΣ) (sq hInj) normalize head_fuel product)
    = Some result) in found.
  injection found as same. subst result.
  rw normalize_product_caches_subject.
  destruct inferred as [t [A hpf]].
  unfold expose_product_head in head_exposed.
  destruct (expose_type_head (sq wfΣ) (sq hInj) normalize head_fuel Γ A
    (is_type_of_typing (sq wfΣ) (map_squash fst hpf))) as [[X e]|];
    [|discriminate head_exposed].
  destruct X; try discriminate head_exposed.
  injection head_exposed as same. subst product. reflexivity.
Qed.

(** Sorting a convertible reconstruction succeeds, preserving subject
    agreement and comparing the chosen universe with the reference one.  The
    agreement is a proposition: the certificates it is read from are. *)
Theorem expose_reconstructed_sort {Γ raw t s}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : ∥ cumulSpec0 typing Σ Γ Conv t inferred.π1 (tSort s) ∥) :
  exists result, (expose_sort (sq wfΣ) (sq hInj) normalize head_fuel inferred
      = Some result) /\
    (∥ cumulSpec0 typing Σ Γ Conv t result.π1 (tSort s) ∥ /\
      compare_sort Σ Conv s result.π2.π1).
Proof.
  destruct inferred as [t0 [I hpf]]. cbn in subjects |- *.
  destruct (exposure_of_reader (sq wfΣ) (sq hInj) normalize reads Γ I
    (is_type_of_typing (sq wfΣ) (map_squash fst hpf))) as [[u e] runs].
  pose proof (conv := subjects). destruct conv as [conv0].
  destruct (expose_sort_complete wfΣ hInj normalize head_fuel hpf
    (sq (cumul_typing wfΣ Γ Conv t t0 (tSort s) conv0).2) u e runs)
    as [result [success same]].
  exists result. split; [exact success|].
  assert (agreement : cumulSpec0 typing Σ Γ Conv t result.π1 (tSort s)).
  { now rw same. }
  split; [exact (sq agreement)|].
  pose proof (sorted := result.π2.π2). destruct sorted as [[hres readres]].
  exact (sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ Γ Conv t result.π1 (tSort s) agreement).2 hres).
Qed.

(** Checking a convertible reconstruction succeeds and keeps the comparison
    with the reference subject, rather than requiring identical output
    syntax. *)
Theorem check_reconstructed_term {Γ raw t A s}
    (hA : ∥ typing Σ Γ A (tSort s) ∥)
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : ∥ cumulSpec0 typing Σ Γ Conv t inferred.π1 A ∥) :
  exists result, (check_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel hA inferred = Some result) /\
    ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥.
Proof.
  destruct inferred as [t0 [I hpf]]. cbn in subjects |- *.
  pose proof (conv := subjects). destruct conv as [conv0].
  destruct (check_inferred_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel hA hpf (sq (cumul_typing wfΣ Γ Conv t t0 A conv0).2))
    as [result [success same]].
  exists result. split; [exact success|]. apply sq. now rw same.
Qed.

(** Cast checking uses the recovered annotation as the expected type. The
    reference subject can still be compared at its original assigned type. *)
Theorem check_reconstructed_cast {Γ raw t A A' s s'}
    (hA' : ∥ typing Σ Γ A' (tSort s') ∥)
    (types : ∥ cumulSpec0 typing Σ Γ Conv A A' (tSort s) ∥)
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (subjects : ∥ cumulSpec0 typing Σ Γ Conv t inferred.π1 A ∥) :
  exists result, (check_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel hA' inferred = Some result) /\
    ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥.
Proof.
  destruct inferred as [t0 [I hpf]]. cbn in subjects |- *.
  pose proof (conv := subjects). destruct conv as [conv0].
  pose proof (casts := types). destruct casts as [types0].
  pose proof (assigned := (cumul_typing wfΣ Γ Conv t t0 A conv0).2).
  assert (assigned' : typing Σ Γ t0 A').
  { eapply type_Cumul; [exact assigned| |exact types0].
    exact (cumul_typing wfΣ Γ Conv A A' (tSort s) types0).2. }
  destruct (check_inferred_complete wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel hA' hpf (sq assigned')) as [result [success same]].
  exists result. split; [exact success|]. apply sq. now rw same.
Qed.
End SearchAgreement.

Section SingleApplication.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.

(** One application step succeeds for convertible reconstructions of the
    function and argument. The function's product caches need not be equal. *)
Theorem apply_single_argument_complete
    {Γ rawf rawa f a na sA sB A B} (hwΓ : ∥ wf_local Σ Γ ∥)
    (head : inferred_term (Σ := Σ) Γ rawf)
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv f head.π1 (tProd na sA sB A B) ∥)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a argument.π1 A ∥)
    (argument_success : infer Γ hwΓ rawa = Some argument) :
  exists result, (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel infer Γ hwΓ rawf head [rawa] = Some result) /\
    ∥ cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) result.π1
      (subst0 [a] B) ∥.
Proof.
  destruct head as [t0 [I hpf]]. cbn in heads.
  destruct (exposure_of_reader (sq wfΣ) (sq hInj) normalize reads Γ I
    (is_type_of_typing (sq wfΣ) (map_squash fst hpf))) as [[u e] runs].
  pose proof (conv := heads). destruct conv as [conv0].
  destruct (expose_product_complete wfΣ hInj normalize head_fuel hpf
    (sq (cumul_typing wfΣ Γ Conv f t0 (tProd na sA sB A B) conv0).2) u e runs)
    as [product exposed].
  pose proof (same := expose_product_retains_subject wfΣ hInj normalize head_fuel
    (existT _ t0 (existT _ I hpf)) product exposed).
  destruct product as [f' [na' [sA' [sB' [A' [B' hp]]]]]].
  pose proof (hpcopy := hp). destruct hpcopy as [[[[hf' hAdecl] hB'] readf']].
  cbn in same.
  assert (heads' : cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B)).
  { now rw same. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ)
    (cumul_typing wfΣ Γ Conv f f' (tProd na sA sB A B) heads').1)
    as [s old_product].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf') as [s' new_product].
  destruct (reconstructed_type_conversion wfΣ heads' hf') as [r products].
  destruct (property1_product_injective hInj Γ na na' sA sA' sB sB' A A' B B'
    s s' r old_product new_product products)
    as [names [domains [wf_domains [codomains [wf_codomains [domain_types codomain_types]]]]]].
  (* the expected type the step checks the argument against is the one the
     exposure's own certificate gives, so it is taken from the goal *)
  cbn [apply_arguments]. rw exposed argument_success.
  match goal with
  | |- context [check_inferred ?a ?b ?c ?d ?e ?g ?h ?cert argument] =>
    destruct (answered (check_reconstructed_cast wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel cert (sq domain_types) argument arguments))
      as [checked [checked_success checked_agreement]]
  end.
  rw checked_success.
  pose proof (agreed := checked_agreement). destruct agreed as [agreed0].
  destruct checked as [a' ha']. cbn in agreed0.
  eexists. split; [reflexivity|]. apply sq.
  exact (reconstructed_application_conversion wfΣ hInj heads' agreed0 hf').
Qed.

Theorem apply_append_argument_complete
    {Γ rawf rawa f a na sA sB A B} (hwΓ : ∥ wf_local Σ Γ ∥)
    (initial : inferred_term (Σ := Σ) Γ rawf) prefixargs
    (prefix : inferred_term (Σ := Σ) Γ (Ast.mkApps rawf prefixargs))
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (prefix_success : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel infer Γ hwΓ rawf initial prefixargs = Some prefix)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv f prefix.π1 (tProd na sA sB A B) ∥)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a argument.π1 A ∥)
    (argument_success : infer Γ hwΓ rawa = Some argument) :
  exists result, (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel infer Γ hwΓ rawf initial (prefixargs ++ [rawa])
      = Some result) /\
    ∥ cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) result.π1
      (subst0 [a] B) ∥.
Proof.
  induction prefixargs as [|first rest ih] in rawf, initial, prefix, prefix_success, heads |- *.
  - cbn [apply_arguments] in prefix_success.
    injection prefix_success as same. subst prefix.
    exact (apply_single_argument_complete hwΓ initial argument heads arguments
      argument_success).
  - cbn [apply_arguments] in prefix_success.
    destruct (expose_product (sq wfΣ) (sq hInj) normalize head_fuel initial)
      as [[f0 [na0 [sA0 [sB0 [A0 [B0 hp0]]]]]]|] eqn:exposed;
      [|discriminate prefix_success].
    destruct (infer Γ hwΓ first) as [first_inferred|] eqn:first_success;
      [|discriminate prefix_success].
    match type of prefix_success with
    | context [check_inferred ?a ?b ?c ?d ?e ?g ?h ?cert first_inferred] =>
      destruct (check_inferred a b c d e g h cert first_inferred)
        as [[a0 ha0]|] eqn:first_checked; [|discriminate prefix_success]
    end.
    match type of prefix_success with
    | context [apply_arguments _ _ _ _ _ _ _ _ _ _ ?newraw ?newhead rest] =>
      destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel infer Γ hwΓ newraw newhead rest)
        as [inner_prefix|] eqn:inner_success;
        [|discriminate prefix_success]
    end.
    destruct inner_prefix as [t [T hpf]].
    injection prefix_success as same. subst prefix.
    cbn [List.app apply_arguments]. rw exposed first_success first_checked.
    match goal with
    | |- context [apply_arguments _ _ _ _ _ _ _ _ _ _ ?newraw ?newhead (rest ++ [rawa])] =>
      destruct (ih newraw newhead (existT _ t (existT _ T hpf)) inner_success heads)
        as [result [success agreement]]
    end.
    rw success. destruct result as [t' [T' hpf']]. cbn in agreement.
    eexists. split; [reflexivity|exact agreement].
Qed.
End SingleApplication.

(** Optional data can be read without inspecting the proofs built from its
    lookup equality. This also preserves a semantic property of the result. *)
Lemma from_some_complete {X Y : Type} {property : Y -> Type} reading next (value : X)
    (found : reading = Some value)
    (complete : forall proof, {result : Y & (next value proof = Some result) * property result}) :
    {result : Y & (from_some reading next = Some result) * property result}.
Proof.
  destruct reading as [present|]; [|discriminate found].
  injection found as equal. subst present. exact (complete eq_refl).
Qed.

Section EmptyArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).

(** A telescope with no assumptions is saturated without any recursive term
    inference. Local definitions are substituted while walking the telescope. *)
Lemma walk_empty_arguments_complete fuel Γ (hwΓ : ∥ wf_local Σ Γ ∥) Δ
    (hwΔ : ∥ wf_local Σ (Γ ,,, List.rev Δ) ∥)
    (typed : ctx_inst (typing Σ) Γ [] Δ) (enough : #|Δ| <= fuel) :
  {result & (walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer fuel Γ hwΓ Δ hwΔ [] = Some result) * (result.π1 = [])}.
Proof.
  induction fuel as [|fuel ih] in Δ, hwΔ, typed, enough |- *;
    destruct Δ as [|[na [b|] A sd] Δ].
  - eexists. split; reflexivity.
  - cbn in enough. lia.
  - cbn in enough. lia.
  - eexists. split; reflexivity.
  - depelim typed.
    destruct (ih (subst_telescope [b] 0 Δ) (telescope_definition_context_sq (sq wfΣ) hwΔ)
      typed ltac:(rw PCUICCtxInst.subst_telescope_length; cbn in enough; lia))
      as [result [success empty]].
    cbn [walk_arguments]. rw success. destruct result as [args hargs].
    eexists. split; [reflexivity|exact empty].
  - depelim typed.
Qed.

Lemma saturated_empty_inductive_complete {Γ ind u md id} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u))) :
  {result & (infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tInd ind u) [] = Some result) * (result.π1 = tInd ind u [])}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ind = Some (md, id)) in lookup.
  cbn [infer_saturated_application].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected] eqn:decision;
    [|exfalso; exact (rejected instance)].
  cbn [fst snd].
  rw decision.
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hwΔ []] =>
    destruct (walk_empty_arguments_complete #|ind_telescope md id u| Γ hwΓ
      (List.rev (ind_telescope md id u)) hwΔ typed ltac:(rw List.length_rev; reflexivity))
      as [arguments [success empty]]
  end.
  rw success. destruct arguments as [args hargs].
  eexists. split; [reflexivity|]. cbn in empty.
  change (tInd ind u args = tInd ind u []). now rw empty.
Qed.

Lemma saturated_empty_constructor_complete {Γ ind k u md id cd} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u))) :
  {result & (infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tConstruct ind k u) [] = Some result) * (result.π1 = tConstruct ind k u [])}.
Proof.
  pose proof (lookup := declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind k = Some (md, id, cd)) in lookup.
  cbn [infer_saturated_application].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [accepted|rejected] eqn:decision;
    [|exfalso; exact (rejected instance)].
  cbn [fst snd].
  rw decision.
  match goal with
  | |- context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hwΔ []] =>
    destruct (walk_empty_arguments_complete #|cstr_telescope ind md cd u| Γ hwΓ
      (List.rev (cstr_telescope ind md cd u)) hwΔ typed ltac:(rw List.length_rev; reflexivity))
      as [arguments [success empty]]
  end.
  rw success. destruct arguments as [args hargs].
  eexists. split; [reflexivity|]. cbn in empty.
  change (tConstruct ind k u args = tConstruct ind k u []). now rw empty.
Qed.
End EmptyArguments.

Lemma empty_arguments_context {cf : checker_flags} {Σ : global_env_ext} {Γ Γ' Δ}
    (typed : ctx_inst (typing Σ) Γ [] Δ) : ctx_inst (typing Σ) Γ' [] Δ.
Proof. revert Γ'. depind typed; intros Γ'; constructor; eauto. Qed.

Section ExecutableCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.
Local Abbreviation search :=
  (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel guards).

(** The agreement is a proposition: it is read from the squashed certificates
    the search returns. *)
Definition inference_agreement Γ raw t A fuel (hwΓ : ∥ wf_local Σ Γ ∥) : Type :=
  {result & (search fuel Γ hwΓ raw = Some result) *
    ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}.

(** Context conversion is part of the induction statement: binder annotations
    recovered from a domain can differ from the reference annotations. *)
Definition eventual_reconstruction Γ raw t A : Type :=
  forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ ->
    eventually (fun fuel => forall hwΓ', inference_agreement Γ' raw t A fuel hwΓ').

Lemma search_rel_complete fuel {Γ n A} (hwΓ : ∥ wf_local Σ Γ ∥)
    (typed : ∥ typing Σ Γ (tRel n) A ∥) :
    inference_agreement Γ (Ast.tRel n) (tRel n) A (S fuel) hwΓ.
Proof.
  (* the declaration is read from the context, and the derivation only says
     that the reading succeeds, which is a proposition *)
  assert (answers : nth_error Γ n <> None).
  { pose proof (ht := typed). destruct ht as [ht0].
    destruct (principal_type_complete wfΣ ht0) as [T [found principal]].
    cbn [principal_type] in found.
    destruct (nth_error Γ n); [discriminate|discriminate found]. }
  destruct (nth_error Γ n) as [decl|] eqn:lookup; [|contradiction].
  unfold inference_agreement. cbn [infer_template].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct reduced_principal_type as [B hB].
  eexists. split; [reflexivity|].
  pose proof (ht := typed). destruct ht as [ht0]. apply sq.
  now apply cumul_Refl.
Qed.

Lemma search_sort_complete fuel {Γ s} (hwΓ : ∥ wf_local Σ Γ ∥) (valid : wf_sort Σ s) :
    inference_agreement Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)) (S fuel) hwΓ.
Proof.
  unfold inference_agreement. cbn [infer_template].
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [accepted|rejected].
  - eexists. split; [reflexivity|].
    pose proof (ctx := hwΓ). destruct ctx as [hw]. apply sq.
    apply cumul_Refl. now apply type_Sort.
  - exfalso. exact (rejected valid).
Qed.

Lemma search_const_complete fuel {Γ c u decl} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_constant Σ c decl)
    (instance : consistent_instance_ext Σ decl.(cst_universes) u) :
  inference_agreement Γ (Ast.tConst c u) (tConst c u) decl.(cst_type)@[u] (S fuel) hwΓ.
Proof.
  pose proof (lookup := declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constant_lookup_gen in lookup.
  change (lookup_constant Σ c = Some decl) in lookup.
  unfold inference_agreement. cbn [infer_template].
  eapply from_some_complete; [exact lookup|]. intro certificate.
  destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [accepted|rejected].
  - eexists. split; [reflexivity|].
    pose proof (ctx := hwΓ). destruct ctx as [hw]. apply sq.
    apply cumul_Refl. now eapply type_Const.
  - exfalso. exact (rejected instance).
Qed.

Lemma search_empty_inductive_complete fuel {Γ ind u md id} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u))) :
  inference_agreement Γ (Ast.tInd ind u) (tInd ind u []) (tSort id.(ind_sort)@[u]) (S fuel) hwΓ.
Proof.
  destruct (saturated_empty_inductive_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
    (search fuel) hwΓ declared instance typed) as [result [found same]].
  unfold inference_agreement. cbn [infer_template]. rw found.
  exists result. split; [reflexivity|].
  pose proof (ctx := hwΓ). destruct ctx as [hw]. apply sq. rw same.
  apply cumul_Refl. now eapply type_Ind.
Qed.

Lemma search_empty_constructor_complete fuel {Γ ind k u md id cd} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u))) :
  inference_agreement Γ (Ast.tConstruct ind k u) (tConstruct ind k u [])
    (cstr_node_type ind md cd u []) (S fuel) hwΓ.
Proof.
  destruct (saturated_empty_constructor_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
    (search fuel) hwΓ declared instance typed) as [result [found same]].
  unfold inference_agreement. cbn [infer_template]. rw found.
  exists result. split; [reflexivity|].
  pose proof (ctx := hwΓ). destruct ctx as [hw]. apply sq. rw same.
  apply cumul_Refl. now eapply type_Construct.
Qed.

Lemma reconstruction_Rel {Γ n decl} (hwΓ : ∥ wf_local Σ Γ ∥)
    (lookup : nth_error Γ n = Some decl) :
  eventual_reconstruction Γ (Ast.tRel n) (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. apply search_rel_complete.
  pose proof (ctx := hwΓ'). destruct ctx as [hw'].
  pose proof (ctx0 := hwΓ). destruct ctx0 as [hw].
  pose proof (ctxs := contexts). destruct ctxs as [contexts0]. apply sq.
  eapply context_conversion_typing; [exact contexts0|exact hw'|].
  now eapply type_Rel.
Qed.

Lemma reconstruction_Sort Γ s (valid : wf_sort Σ s) :
  eventual_reconstruction Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. now apply search_sort_complete.
Qed.

Lemma reconstruction_Const Γ c u decl
    (declared : declared_constant Σ c decl)
    (instance : consistent_instance_ext Σ decl.(cst_universes) u) :
  eventual_reconstruction Γ (Ast.tConst c u) (tConst c u) decl.(cst_type)@[u].
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. now apply search_const_complete.
Qed.

Lemma reconstruction_empty_Ind {Γ ind u md id}
    (declared : declared_inductive Σ ind md id)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (ind_telescope md id u))) :
  eventual_reconstruction Γ (Ast.tInd ind u) (tInd ind u []) (tSort id.(ind_sort)@[u]).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. eapply search_empty_inductive_complete; try eassumption.
  exact (empty_arguments_context (Γ' := Γ') typed).
Qed.

Lemma reconstruction_empty_Construct {Γ ind k u md id cd}
    (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (typed : ctx_inst (typing Σ) Γ [] (List.rev (cstr_telescope ind md cd u))) :
  eventual_reconstruction Γ (Ast.tConstruct ind k u) (tConstruct ind k u [])
    (cstr_node_type ind md cd u []).
Proof.
  intros Γ' contexts. exists 1. intros fuel enough hwΓ'.
  destruct fuel; [lia|]. eapply search_empty_constructor_complete; try eassumption.
  exact (empty_arguments_context (Γ' := Γ') typed).
Qed.

(** Sorting, product exposure, and checking change an assignment without
    changing the reference subject. Their induction hypotheses can be reused
    after transporting the new assignment to the reconstructed context. *)
Lemma reconstruction_retype {Γ raw t A B}
    (complete : eventual_reconstruction Γ raw t A)
    (typed : ∥ typing Σ Γ t B ∥) :
  eventual_reconstruction Γ raw t B.
Proof.
  intros Γ' contexts. destruct (complete Γ' contexts) as [bound success].
  exists bound. intros fuel enough hwΓ'.
  destruct (success fuel enough hwΓ') as [result [found subjects]].
  exists result. split; [exact found|].
  pose proof (sub := subjects). destruct sub as [sub0].
  pose proof (ctx := hwΓ'). destruct ctx as [hw'].
  pose proof (ctxs := contexts). destruct ctxs as [contexts0].
  pose proof (ht := typed). destruct ht as [typed0]. apply sq.
  eapply (reconstructed_subject_retype wfΣ); [exact sub0|].
  exact (context_conversion_typing (wfΣ := wfΣ) contexts0 hw' typed0).
Qed.

(** Cast removal is complete once its two inference premises are complete.
    Both recovered terms may differ from the reference terms. *)
Lemma reconstruction_Cast {Γ rawt rawA kind t A s}
    (type_complete : eventual_reconstruction Γ rawA A (tSort s))
    (term_complete : eventual_reconstruction Γ rawt t A) :
  eventual_reconstruction Γ (Ast.tCast rawt kind rawA) t A.
Proof.
  intros Γ' contexts.
  destruct (type_complete Γ' contexts) as [type_bound types].
  destruct (term_complete Γ' contexts) as [term_bound terms].
  exists (S (Nat.max type_bound term_bound)). intros fuel enough hwΓ'.
  destruct fuel as [|fuel]; [lia|].
  destruct (types fuel ltac:(lia) hwΓ') as [inferredA [type_success type_agreement]].
  destruct (terms fuel ltac:(lia) hwΓ') as [inferredt [term_success term_agreement]].
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel inferredA type_agreement))
    as [sorted [sort_success [sorted_agreement sorts]]].
  destruct sorted as [A' [s' hA']].
  destruct (answered (check_reconstructed_cast wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel (map_squash fst hA') sorted_agreement inferredt term_agreement))
    as [checked [check_success checked_agreement]].
  unfold inference_agreement. cbn [infer_template].
  rw type_success sort_success term_success check_success.
  destruct checked as [t' ht'].
  eexists. split; [reflexivity|exact checked_agreement].
Qed.

(** Application nodes produced by the derivation have a head outside an
    application node and a nonempty argument list. *)
Definition application_shape (raw : Ast.term) : Type :=
  match raw with
  | Ast.tApp f args => (Ast.isApp f = false) * (0 < #|args|)
  | _ => unit
  end.

Definition application_shape_statement (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer _ raw _ _ | ej_check _ raw _ _ | ej_sort _ raw _ _
  | ej_product _ raw _ _ _ _ _ _ | ej_inductive _ raw _ _ _ _ => application_shape raw
  | _ => unit
  end.

Lemma annotation_application_shape {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  application_shape_statement j.
Proof.
  induction derivation; cbn [application_shape_statement application_shape] in *;
    try exact tt; try assumption.
  - destruct rawf; cbn [Ast.mkApps application_shape] in *;
      try (split; [reflexivity|cbn; lia]).
    destruct IHderivation1 as [head arguments]. split; [exact head|].
    rw List.length_app. cbn. lia.
  - destruct rawargs; cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
  - destruct rawargs; cbn [Ast.mkApps application_shape];
      [exact tt|split; [reflexivity|cbn; lia]].
Qed.

(** This classifier describes source syntax, without introducing typing or
    conversion rules. Applications may have any nonempty argument spine. *)
Fixpoint core_fragment (raw : Ast.term) : bool :=
  match raw with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ => true
  | Ast.tCast t _ A => core_fragment t && core_fragment A
  | Ast.tProd _ A B | Ast.tLambda _ A B => core_fragment A && core_fragment B
  | Ast.tLetIn _ value A body => core_fragment value && core_fragment A && core_fragment body
  | Ast.tApp f args => core_fragment f && List.forallb core_fragment args
  | _ => false
  end.

Lemma core_application_inputs rawf rawa :
  core_fragment (Ast.mkApps rawf [rawa]) = true ->
  core_fragment rawf = true /\ core_fragment rawa = true.
Proof.
  destruct rawf; cbn [Ast.mkApps core_fragment]; rw ?List.forallb_app;
    cbn; repeat rw andb_true_iff; intuition congruence.
Qed.

Lemma when_verified_result {X : Type} test next (result : X)
    (found : when_verified test next = Some result) :
  {proof : test = true & next proof = Some result}.
Proof. destruct test; [now exists eq_refl|discriminate found]. Qed.

Lemma saturated_core_application_none infer Γ (hwΓ : ∥ wf_local Σ Γ ∥) rawf rawargs
    (supported : core_fragment rawf = true) :
  infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    infer Γ hwΓ rawf rawargs = None.
Proof. destruct rawf; try reflexivity; discriminate supported. Qed.

Lemma search_single_core_application_complete fuel
    {Γ rawf rawa f a na sA sB A B} (hwΓ : ∥ wf_local Σ Γ ∥)
    (canonical : Ast.isApp rawf = false) (supported : core_fragment rawf = true)
    (head : inferred_term (Σ := Σ) Γ rawf)
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (head_success : search fuel Γ hwΓ rawf = Some head)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv f head.π1 (tProd na sA sB A B) ∥)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a argument.π1 A ∥)
    (argument_success : search fuel Γ hwΓ rawa = Some argument) :
  inference_agreement Γ (Ast.mkApps rawf [rawa])
    (tApp na sA sB A B f a) (subst0 [a] B) (S fuel) hwΓ.
Proof.
  assert (same : Ast.mkApps rawf [rawa] = Ast.tApp rawf [rawa]).
  { destruct rawf; cbn in canonical; try discriminate; reflexivity. }
  destruct (answered (apply_single_argument_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel (search fuel) hwΓ head argument heads arguments argument_success)) as [result [success agreement]].
  unfold inference_agreement. rw same. cbn [infer_template]. unfold infer_application.
  apply when_verified_complete; [now rw canonical|]. intro certificate.
  cbn [fst snd].
  rw (saturated_core_application_none (search fuel) Γ hwΓ rawf [rawa] supported) head_success success.
  destruct result as [t [T hpf0]].
  eexists. split; [reflexivity|exact agreement].
Qed.

Lemma search_append_core_application_complete fuel
    {Γ rawhead rawargs rawa f a na sA sB A B} (hwΓ : ∥ wf_local Σ Γ ∥)
    (canonical : Ast.isApp rawhead = false) (nonempty : 0 < #|rawargs|)
    (supported : core_fragment rawhead = true)
    (prefix : inference_agreement Γ (Ast.tApp rawhead rawargs) f (tProd na sA sB A B) (S fuel) hwΓ)
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a argument.π1 A ∥)
    (argument_success : search fuel Γ hwΓ rawa = Some argument) :
  inference_agreement Γ (Ast.tApp rawhead (rawargs ++ [rawa]))
    (tApp na sA sB A B f a) (subst0 [a] B) (S fuel) hwΓ.
Proof.
  destruct prefix as [prefix [prefix_success heads]].
  destruct rawargs as [|first rest]; [cbn in nonempty; lia|].
  cbn [infer_template] in prefix_success. unfold infer_application in prefix_success.
  destruct (when_verified_result _ _ _ prefix_success) as [certificate prefix_found].
  cbn [fst snd] in prefix_found.
  rw (saturated_core_application_none (search fuel) Γ hwΓ rawhead (first :: rest) supported) in prefix_found.
  destruct (search fuel Γ hwΓ rawhead) as [head|] eqn:head_success; [|discriminate prefix_found].
  destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    (search fuel) Γ hwΓ rawhead head (first :: rest)) as [[t [T hpf]]|] eqn:walked;
    [|discriminate prefix_found].
  injection prefix_found as same. subst prefix.
  destruct (answered (apply_append_argument_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel (search fuel) hwΓ head (first :: rest) (existT _ t (existT _ T hpf))
    argument walked heads arguments argument_success)) as [result [success agreement]].
  unfold inference_agreement. cbn [infer_template]. unfold infer_application.
  apply when_verified_complete; [now rw canonical|]. intro certificate'.
  cbn [List.app fst snd].
  rw (saturated_core_application_none (search fuel) Γ hwΓ rawhead (first :: rest ++ [rawa]) supported)
    head_success success.
  destruct result as [t' [T' hpf1]].
  eexists. split; [reflexivity|exact agreement].
Qed.

(** A single bound works in every converted context. This lets a binder body
    use the context chosen by domain inference at the current fuel value. *)
Definition uniform_reconstruction Γ raw t A : Type :=
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hwΓ',
    inference_agreement Γ' raw t A fuel hwΓ').

Lemma uniform_reconstruction_eventual {Γ raw t A}
    (complete : uniform_reconstruction Γ raw t A) : eventual_reconstruction Γ raw t A.
Proof.
  intros Γ' contexts. destruct complete as [bound success].
  exists bound. intros fuel enough hwΓ'. exact (success fuel enough Γ' contexts hwΓ').
Qed.

Lemma uniform_reconstruction_retype {Γ raw t A B}
    (complete : uniform_reconstruction Γ raw t A)
    (typed : ∥ typing Σ Γ t B ∥) :
  uniform_reconstruction Γ raw t B.
Proof.
  destruct complete as [bound success]. exists bound. intros fuel enough Γ' contexts hwΓ'.
  destruct (success fuel enough Γ' contexts hwΓ') as [result [found subjects]].
  exists result. split; [exact found|].
  pose proof (sub := subjects). destruct sub as [sub0].
  pose proof (ctx := hwΓ'). destruct ctx as [hw'].
  pose proof (ctxs := contexts). destruct ctxs as [contexts0].
  pose proof (ht := typed). destruct ht as [typed0]. apply sq.
  eapply (reconstructed_subject_retype wfΣ); [exact sub0|].
  exact (context_conversion_typing (wfΣ := wfΣ) contexts0 hw' typed0).
Qed.

Lemma uniform_reconstruction_Rel {Γ n decl} (hwΓ : ∥ wf_local Σ Γ ∥)
    (lookup : nth_error Γ n = Some decl) :
  uniform_reconstruction Γ (Ast.tRel n) (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  exists 1. intros fuel enough Γ' contexts hwΓ'.
  destruct fuel; [lia|]. apply search_rel_complete.
  pose proof (ctx := hwΓ'). destruct ctx as [hw'].
  pose proof (ctx0 := hwΓ). destruct ctx0 as [hw].
  pose proof (ctxs := contexts). destruct ctxs as [contexts0]. apply sq.
  eapply context_conversion_typing; [exact contexts0|exact hw'|].
  now eapply type_Rel.
Qed.

Lemma uniform_reconstruction_Sort Γ s (valid : wf_sort Σ s) :
  uniform_reconstruction Γ (Ast.tSort s) (tSort s) (tSort (Sort.super s)).
Proof.
  exists 1. intros fuel enough Γ' contexts hwΓ'.
  destruct fuel; [lia|]. now apply search_sort_complete.
Qed.

Lemma uniform_reconstruction_Const Γ c u decl
    (declared : declared_constant Σ c decl)
    (instance : consistent_instance_ext Σ decl.(cst_universes) u) :
  uniform_reconstruction Γ (Ast.tConst c u) (tConst c u) decl.(cst_type)@[u].
Proof.
  exists 1. intros fuel enough Γ' contexts hwΓ'.
  destruct fuel; [lia|]. now apply search_const_complete.
Qed.

Lemma uniform_reconstruction_Cast {Γ rawt rawA kind t A s}
    (type_complete : uniform_reconstruction Γ rawA A (tSort s))
    (term_complete : uniform_reconstruction Γ rawt t A) :
  uniform_reconstruction Γ (Ast.tCast rawt kind rawA) t A.
Proof.
  destruct type_complete as [type_bound types].
  destruct term_complete as [term_bound terms].
  exists (S (Nat.max type_bound term_bound)). intros fuel enough Γ' contexts hwΓ'.
  destruct fuel as [|fuel]; [lia|].
  destruct (types fuel ltac:(lia) Γ' contexts hwΓ') as [inferredA [type_success type_agreement]].
  destruct (terms fuel ltac:(lia) Γ' contexts hwΓ') as [inferredt [term_success term_agreement]].
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel inferredA type_agreement))
    as [sorted [sort_success [sorted_agreement sorts]]].
  destruct sorted as [A' [s' hA']].
  destruct (answered (check_reconstructed_cast wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel (map_squash fst hA') sorted_agreement inferredt term_agreement))
    as [checked [check_success checked_agreement]].
  unfold inference_agreement. cbn [infer_template].
  rw type_success sort_success term_success check_success.
  destruct checked as [t' ht'].
  eexists. split; [reflexivity|exact checked_agreement].
Qed.

Lemma uniform_reconstruction_Prod {Γ na rawA rawB A B sA sB}
    (relevance : isSortRel sA na.(binder_relevance))
    (domain_complete : uniform_reconstruction Γ rawA A (tSort sA))
    (codomain_complete : uniform_reconstruction (Γ ,, vass na sA A) rawB B (tSort sB)) :
  uniform_reconstruction Γ (Ast.tProd na rawA rawB)
    (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  destruct domain_complete as [domain_bound domains].
  destruct codomain_complete as [codomain_bound codomains].
  exists (S (Nat.max domain_bound codomain_bound)). intros fuel enough Γ' contexts hwΓ'.
  destruct fuel as [|fuel]; [lia|].
  destruct (domains fuel ltac:(lia) Γ' contexts hwΓ') as [inferredA [domain_success domain_agreement]].
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel
    inferredA domain_agreement))
    as [[A' [sA' hA']] [sort_success [sorted_agreement sorts]]].
  cbn in sorted_agreement, sorts.
  (* the recovered domain's relevance is a proposition, so it is proved with
     the certificates opened *)
  assert (new_relevance : relevance_of_sort sA' = na.(binder_relevance)).
  { pose proof (ag := sorted_agreement). destruct ag as [ag0].
    pose proof (hs := hA'). destruct hs as [[hA'0 readA']].
    exact (reconstructed_domain_relevance wfΣ hInj hNorm ag0 hA'0 relevance). }
  unfold inference_agreement. cbn [infer_template]. rw domain_success sort_success.
  destruct (Classes.eq_dec (relevance_of_sort sA') na.(binder_relevance)) as [rel|rejected];
    [|exfalso; exact (rejected new_relevance)].
  pose (hw_new := cons_abs_sq (sq wfΣ) hwΓ' (map_squash fst hA') rel).
  pose proof (body_contexts := sq3 (fun c ag h0 =>
    recovered_assumption_context wfΣ hInj hNorm (na := na) c ag h0)
    contexts sorted_agreement (map_squash fst hA')).
  destruct (codomains fuel ltac:(lia) (Γ' ,, vass na sA' A') body_contexts hw_new)
    as [inferredB [codomain_success codomain_agreement]].
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel
    inferredB codomain_agreement))
    as [[B' [sB' hB']] [codomain_sort_success [sorted_codomains codomain_sorts]]].
  rw codomain_success codomain_sort_success.
  eexists. split; [reflexivity|].
  pose proof (ag := sorted_agreement). destruct ag as [ag0].
  pose proof (cod := sorted_codomains). destruct cod as [cod0].
  pose proof (hs := hA'). destruct hs as [[hA'0 readA']].
  pose proof (hs' := hB'). destruct hs' as [[hB'0 readB']].
  pose proof (ctx := hwΓ'). destruct ctx as [hw']. apply sq.
  pose proof (hA := (cumul_typing wfΣ Γ' Conv A A' (tSort sA) ag0).1).
  pose proof (old_decl := recovered_assumption hA relevance).
  pose proof (wf_old := localenv_cons_abs hw' old_decl).
  pose proof (same_contexts := reconstruction_context_assumption wfΣ
    (cumul_ctx_pb_refl hw') (eq_binder_annot_refl na) sorts ag0).
  eapply (reconstructed_product_conversion wfΣ hInj hNorm); try eassumption.
  exact (context_conversion_cumulSpec0 (wfΣ := wfΣ) same_contexts wf_old cod0).
Qed.

Lemma uniform_reconstruction_Lambda {Γ na rawA rawbody A body B sA sB}
    (relevance : isSortRel sA na.(binder_relevance))
    (old_codom : ∥ typing Σ (Γ ,, vass na sA A) B (tSort sB) ∥)
    (domain_complete : uniform_reconstruction Γ rawA A (tSort sA))
    (body_complete : uniform_reconstruction (Γ ,, vass na sA A) rawbody body B) :
  uniform_reconstruction Γ (Ast.tLambda na rawA rawbody)
    (tLambda na sA sB A B body) (tProd na sA sB A B).
Proof.
  destruct domain_complete as [domain_bound domains].
  destruct body_complete as [body_bound bodies].
  exists (S (Nat.max domain_bound body_bound)). intros fuel enough Γ' contexts hwΓ'.
  destruct fuel as [|fuel]; [lia|].
  destruct (domains fuel ltac:(lia) Γ' contexts hwΓ') as [inferredA [domain_success domain_agreement]].
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel
    inferredA domain_agreement))
    as [[A' [sA' hA']] [sort_success [sorted_agreement sorts]]].
  cbn in sorted_agreement, sorts.
  assert (new_relevance : relevance_of_sort sA' = na.(binder_relevance)).
  { pose proof (ag := sorted_agreement). destruct ag as [ag0].
    pose proof (hs := hA'). destruct hs as [[hA'0 readA']].
    exact (reconstructed_domain_relevance wfΣ hInj hNorm ag0 hA'0 relevance). }
  unfold inference_agreement. cbn [infer_template]. rw domain_success sort_success.
  destruct (Classes.eq_dec (relevance_of_sort sA') na.(binder_relevance)) as [rel|rejected];
    [|exfalso; exact (rejected new_relevance)].
  pose (hw_new := cons_abs_sq (sq wfΣ) hwΓ' (map_squash fst hA') rel).
  pose proof (body_contexts := sq3 (fun c ag h0 =>
    recovered_assumption_context wfΣ hInj hNorm (na := na) c ag h0)
    contexts sorted_agreement (map_squash fst hA')).
  destruct (bodies fuel ltac:(lia) (Γ' ,, vass na sA' A') body_contexts hw_new)
    as [[body' [B' hbody']] [body_success body_agreement]].
  (* The total reader recovers the body's assigned sort. *)
  destruct (reads (Γ' ,, vass na sA' A') B'
    (is_type_of_typing (sq wfΣ) (map_squash fst hbody')))
    as [[sB' hB'sorted] codomain_sort_success].
  change (computed_assigned_sort (sq wfΣ) (sq hInj) normalize head_fuel
    (map_squash fst hbody') = Some (existT _ sB' hB'sorted)) in codomain_sort_success.
  rw body_success codomain_sort_success.
  destruct (normalize_cache_products (sq wfΣ) (sq hInj) normalize (size B') head_fuel
    (Γ' ,, vass na sA' A') B' sB' hB'sorted) as [B'' cache].
  eexists. split; [reflexivity|].
  pose proof (ag := sorted_agreement). destruct ag as [ag0].
  pose proof (bag := body_agreement). destruct bag as [bag0].
  pose proof (hs := hA'). destruct hs as [[hA'0 readA']].
  pose proof (hb := hbody'). destruct hb as [[hbody'0 readbody']].
  destruct cache as [[[cache_typed cache_conversion] cache_normal]].
  assert (cached_body : typing Σ (Γ' ,, vass na sA' A') body' B'').
  { eapply type_Cumul; [exact hbody'0|exact cache_typed|exact cache_conversion]. }
  pose proof (ctx := hwΓ'). destruct ctx as [hw'].
  pose proof (ctxs := contexts). destruct ctxs as [contexts0].
  pose proof (oc := old_codom). destruct oc as [old_codom0]. apply sq.
  pose proof (hA := (cumul_typing wfΣ Γ' Conv A A' (tSort sA) ag0).1).
  pose proof (old_decl := recovered_assumption hA relevance).
  pose proof (wf_old := localenv_cons_abs hw' old_decl).
  pose proof (same_contexts := reconstruction_context_assumption wfΣ
    (cumul_ctx_pb_refl hw') (eq_binder_annot_refl na) sorts ag0).
  pose proof (reference_contexts := reconstruction_context_assumption wfΣ
    contexts0 (eq_binder_annot_refl na) ltac:(reflexivity)
    (cumul_Refl typing Σ Γ' Conv A (tSort sA) hA)).
  eapply (reconstructed_lambda_conversion wfΣ hInj hNorm); try eassumption.
  - exact (context_conversion_typing (wfΣ := wfΣ) reference_contexts wf_old old_codom0).
  - exact (context_conversion_cumulSpec0 (wfΣ := wfΣ) same_contexts wf_old bag0).
Qed.

Lemma uniform_reconstruction_LetIn {Γ na rawvalue rawA rawbody value A body B sA sB}
    (relevance : isSortRel sA na.(binder_relevance))
    (old_codom : ∥ typing Σ (Γ ,, vdef na sA value A) B (tSort sB) ∥)
    (domain_complete : uniform_reconstruction Γ rawA A (tSort sA))
    (value_complete : uniform_reconstruction Γ rawvalue value A)
    (body_complete : uniform_reconstruction (Γ ,, vdef na sA value A) rawbody body B) :
  uniform_reconstruction Γ (Ast.tLetIn na rawvalue rawA rawbody)
    (tLetIn na sA value A body B) (subst0 [value] B).
Proof.
  destruct domain_complete as [domain_bound domains].
  destruct value_complete as [value_bound values].
  destruct body_complete as [body_bound bodies].
  exists (S (Nat.max domain_bound (Nat.max value_bound body_bound))).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  destruct (domains fuel ltac:(lia) Γ' contexts hwΓ') as [inferredA [domain_success domain_agreement]].
  destruct (answered (expose_reconstructed_sort wfΣ hInj hNorm normalize head_fuel
    inferredA domain_agreement))
    as [[A' [sA' hA']] [sort_success [sorted_agreement sorts]]].
  cbn in sorted_agreement, sorts.
  assert (new_relevance : relevance_of_sort sA' = na.(binder_relevance)).
  { pose proof (ag := sorted_agreement). destruct ag as [ag0].
    pose proof (hs := hA'). destruct hs as [[hA'0 readA']].
    exact (reconstructed_domain_relevance wfΣ hInj hNorm ag0 hA'0 relevance). }
  unfold inference_agreement. cbn [infer_template]. rw domain_success sort_success.
  destruct (Classes.eq_dec (relevance_of_sort sA') na.(binder_relevance)) as [rel|rejected];
    [|exfalso; exact (rejected new_relevance)].
  destruct (values fuel ltac:(lia) Γ' contexts hwΓ') as [inferred_value [value_success value_agreement]].
  destruct (answered (check_reconstructed_cast wfΣ hInj hNorm hComparison normalize conversion_budget
    head_fuel (map_squash fst hA') sorted_agreement inferred_value value_agreement))
    as [[value' hvalue'] [check_success checked_agreement]].
  rw value_success check_success.
  pose (hw_new := cons_def_sq (sq wfΣ) hwΓ' (map_squash fst hA') rel
    (map_squash fst hvalue')).
  pose proof (body_contexts := sq4 (fun c ag ca h0 =>
    recovered_definition_context wfΣ hInj hNorm (na := na) c ag ca h0)
    contexts sorted_agreement checked_agreement (map_squash fst hA')).
  destruct (bodies fuel ltac:(lia) (Γ' ,, vdef na sA' value' A') body_contexts hw_new)
    as [[body' [B' hbody']] [body_success body_agreement]].
  destruct (reads (Γ' ,, vdef na sA' value' A') B'
    (is_type_of_typing (sq wfΣ) (map_squash fst hbody')))
    as [[sB' hB'sorted] codomain_sort_success].
  change (computed_assigned_sort (sq wfΣ) (sq hInj) normalize head_fuel
    (map_squash fst hbody') = Some (existT _ sB' hB'sorted)) in codomain_sort_success.
  rw body_success codomain_sort_success.
  destruct (normalize_cache_products (sq wfΣ) (sq hInj) normalize (size B') head_fuel
    (Γ' ,, vdef na sA' value' A') B' sB' hB'sorted) as [B'' cache].
  eexists. split; [reflexivity|].
  pose proof (ag := sorted_agreement). destruct ag as [ag0].
  pose proof (cag := checked_agreement). destruct cag as [cag0].
  pose proof (bag := body_agreement). destruct bag as [bag0].
  pose proof (hs := hA'). destruct hs as [[hA'0 readA']].
  pose proof (hb := hbody'). destruct hb as [[hbody'0 readbody']].
  destruct cache as [[[cache_typed cache_conversion] cache_normal]].
  assert (cached_body : typing Σ (Γ' ,, vdef na sA' value' A') body' B'').
  { eapply type_Cumul; [exact hbody'0|exact cache_typed|exact cache_conversion]. }
  pose proof (ctx := hwΓ'). destruct ctx as [hw'].
  pose proof (ctxs := contexts). destruct ctxs as [contexts0].
  pose proof (oc := old_codom). destruct oc as [old_codom0]. apply sq.
  pose proof (hA := (cumul_typing wfΣ Γ' Conv A A' (tSort sA) ag0).1).
  pose proof (hvalue := (cumul_typing wfΣ Γ' Conv value value' A cag0).1).
  pose proof (old_decl := recovered_definition hA relevance hvalue).
  pose proof (wf_old := localenv_cons_def hw' old_decl).
  pose proof (same_contexts := reconstruction_context_definition wfΣ
    (cumul_ctx_pb_refl hw') (eq_binder_annot_refl na) sorts cag0 ag0).
  pose proof (reference_contexts := reconstruction_context_definition wfΣ
    contexts0 (eq_binder_annot_refl na) ltac:(reflexivity)
    (cumul_Refl typing Σ Γ' Conv value A hvalue)
    (cumul_Refl typing Σ Γ' Conv A (tSort sA) hA)).
  eapply (reconstructed_let_conversion wfΣ hInj hNorm); try eassumption.
  - exact (context_conversion_typing (wfΣ := wfΣ) reference_contexts wf_old old_codom0).
  - exact (context_conversion_cumulSpec0 (wfΣ := wfΣ) same_contexts wf_old bag0).
Qed.

Lemma uniform_reconstruction_App {Γ rawf rawa f a na sA sB A B}
    (shape : application_shape rawf) (supported : core_fragment rawf = true)
    (head_complete : uniform_reconstruction Γ rawf f (tProd na sA sB A B))
    (argument_complete : uniform_reconstruction Γ rawa a A) :
  uniform_reconstruction Γ (Ast.mkApps rawf [rawa])
    (tApp na sA sB A B f a) (subst0 [a] B).
Proof.
  destruct head_complete as [head_bound heads].
  destruct argument_complete as [argument_bound arguments].
  exists (S (Nat.max head_bound argument_bound)). intros fuel enough Γ' contexts hwΓ'.
  destruct fuel as [|fuel]; [lia|].
  destruct (arguments fuel ltac:(lia) Γ' contexts hwΓ') as [argument [argument_success argument_agreement]].
  destruct (Ast.isApp rawf) eqn:app.
  - destruct rawf; cbn in app; try discriminate app.
    destruct shape as [canonical nonempty].
    cbn [core_fragment] in supported. apply andb_true_iff in supported as [head_supported arguments_supported].
    cbn [Ast.mkApps].
    eapply search_append_core_application_complete; try eassumption.
    exact (heads (S fuel) ltac:(lia) Γ' contexts hwΓ').
  - destruct (heads fuel ltac:(lia) Γ' contexts hwΓ') as [head [head_success head_agreement]].
    eapply search_single_core_application_complete; eassumption.
Qed.

(** This syntax fragment already includes non-reflexive type checks and nested
    cast removal. It imposes no typing or conversion rules of its own. *)
Fixpoint cast_fragment (raw : Ast.term) : bool :=
  match raw with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ => true
  | Ast.tCast t _ A => cast_fragment t && cast_fragment A
  | _ => false
  end.

Definition cast_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      cast_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> eventual_reconstruction Γ raw t A
  | ej_sort Γ raw t s =>
      cast_fragment raw = true -> ∥ wf_local Σ Γ ∥ ->
        eventual_reconstruction Γ raw t (tSort s)
  | _ => unit
  end.

(** Completeness is proved by induction on the existing annotation derivation;
    the checking and sorting cases reuse its PCUIC recovery theorem. *)
Theorem annotation_cast_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  cast_fragment_reconstruction j.
Proof.
  induction derivation; cbn [cast_fragment_reconstruction cast_fragment] in *;
    try exact tt; try (intros fragment hw; discriminate fragment).
  - intros fragment hw. now apply reconstruction_Rel.
  - intros fragment hw. now apply reconstruction_Sort.
  - intros fragment hw. destruct rawf; discriminate fragment.
  - intros fragment hw. apply andb_true_iff in fragment as [term_fragment type_fragment].
    eapply reconstruction_Cast; [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. now apply reconstruction_Const.
  - intros fragment hw. destruct rawargs; discriminate fragment.
  - intros fragment hw. destruct rawargs; discriminate fragment.
  - intros fragment hw. eapply reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize
        conversion_budget derivation hw) (sq w)).
  - intros fragment hw. eapply reconstruction_retype; [now apply IHderivation|].
    pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison
      normalize conversion_budget derivation hw).
    destruct rec as [rec0].
    pose proof (conv := (isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      conversion_budget normalize (sq hinferred) (sq hexpected)
      (TemplateBidirectional.sort_sorting wfΣ hinferred)).1 e).
    destruct conv as [conv0]. apply sq.
    eapply type_Cumul; [exact rec0|exact hexpected|exact conv0].
Qed.

(** The public checking function recovers a convertible PCUIC term from any
    checking derivation in the fragment, at every sufficiently large fuel. *)
Theorem check_cast_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_check Γ raw t A)) (supported : cast_fragment raw = true)
    (hwΓ : ∥ wf_local Σ Γ ∥) (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_cast_fragment_complete derivation supported hwΓ
    Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ)) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough hwΓ) as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects].
  unfold check_template. now rw found.
Qed.
Definition core_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      core_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform_reconstruction Γ raw t A
  | ej_sort Γ raw t s =>
      core_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform_reconstruction Γ raw t (tSort s)
  | ej_product Γ raw t na sA sB A B =>
      core_fragment raw = true -> ∥ wf_local Σ Γ ∥ ->
        uniform_reconstruction Γ raw t (tProd na sA sB A B)
  | _ => unit
  end.

Theorem annotation_core_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  core_fragment_reconstruction j.
Proof.
  induction derivation; cbn [core_fragment_reconstruction core_fragment] in *;
    try exact tt; try (intros fragment hw; discriminate fragment).
  - intros fragment hw. now apply uniform_reconstruction_Rel.
  - intros fragment hw. now apply uniform_reconstruction_Sort.
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment codomain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hw_body := cons_abs_sq (sq wfΣ) hw hA e).
    eapply uniform_reconstruction_Prod; [exact e|now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment body_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hw_body := cons_abs_sq (sq wfΣ) hw hA e).
    eapply uniform_reconstruction_Lambda; [exact e| |now apply IHderivation1|now apply IHderivation2].
    exact (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 hw_body).
  - intros fragment hw. apply andb_true_iff in fragment as [head_fragment body_fragment].
    apply andb_true_iff in head_fragment as [value_fragment domain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hvalue := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2 hw).
    pose proof (hw_body := cons_def_sq (sq wfΣ) hw hA e hvalue).
    eapply uniform_reconstruction_LetIn;
      [exact e| |now apply IHderivation1|now apply IHderivation2|now apply IHderivation3].
    exact (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation4 hw_body).
  - intros fragment hw. destruct (core_application_inputs rawf rawa fragment) as [head_fragment argument_fragment].
    eapply uniform_reconstruction_App; [|exact head_fragment|now apply IHderivation1|now apply IHderivation2].
    exact (annotation_application_shape derivation1).
  - intros fragment hw. apply andb_true_iff in fragment as [term_fragment type_fragment].
    eapply uniform_reconstruction_Cast; [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. now apply uniform_reconstruction_Const.
  - intros fragment hw. destruct rawargs; discriminate fragment.
  - intros fragment hw. destruct rawargs; discriminate fragment.
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
      conversion_budget derivation hw).
    destruct rec as [rec0].
    pose proof (conv := (isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      conversion_budget normalize (sq hinferred) (sq hexpected)
      (TemplateBidirectional.sort_sorting wfΣ hinferred)).1 e).
    destruct conv as [conv0]. apply sq.
    eapply type_Cumul; [exact rec0|exact hexpected|exact conv0].
Qed.

Theorem check_core_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_check Γ raw t A)) (supported : core_fragment raw = true)
    (hwΓ : ∥ wf_local Σ Γ ∥) (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_core_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ)
    as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects].
  unfold check_template. now rw found.
Qed.
End ExecutableCompleteness.
