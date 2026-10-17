(* Distributed under the terms of the MIT license. *)
(** Type-reader simulation cases for erased PCUIC sources. Retyping accounts
    for types that differ from the source's stored annotations. The smaller
    reader calls in the binder cases are premises for simulation induction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible
  PCUICWfUniverses PCUICConversionBoundary PCUICSubstitution PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionInference
  TemplateAnnotationCompleteness TemplateElaborationCompleteness TemplateConversionVariables TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ReaderLeaves.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A trailing type conversion does not prevent reading the canonical type
    fixed by the source node. Reversing its typed conversion chain retypes
    the original subject, so no new annotated subject is constructed. *)
Lemma template_source_head_typing {Γ t A B} :
  typing Σ Γ t A -> head_type Σ Γ t B -> typing Σ Γ t B.
Proof.
  intros typed canonical.
  destruct (typing_head_chain typed) as [C [source chain]].
  pose proof (head_type_unique wfΣ source canonical) as same. subst C.
  exact (type_chain_with_sortings (chain_sym chain)
    (chain_target_sortings_of wfΣ (chain_sym chain)) t typed).
Qed.

Theorem template_rel_reader_sound declarations universes n {Γ i d A}
  (typed : typing Σ Γ (tRel i) A) (selected : nth_error Γ i = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tRel i)) =
    Some (trans (lift (S i) 0 d.(decl_type)))) *
  typing Σ Γ (tRel i) (lift (S i) 0 d.(decl_type)).
Proof.
  split; [now apply template_infer_trans_rel|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.

Theorem template_sort_reader_sound declarations universes n {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tSort s)) =
    Some (trans (tSort (Sort.super s)))) *
  typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof.
  split; [apply template_infer_trans_sort|].
  eapply template_source_head_typing; [exact typed|constructor].
Qed.

Theorem template_fix_reader_sound declarations universes n {Γ ds idx d A}
  (typed : typing Σ Γ (tFix ds idx) A) (selected : nth_error ds idx = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tFix ds idx)) =
    Some (trans d.(dtype))) * typing Σ Γ (tFix ds idx) d.(dtype).
Proof.
  split; [now apply template_infer_trans_fix|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.

Theorem template_cofix_reader_sound declarations universes n {Γ ds idx d A}
  (typed : typing Σ Γ (tCoFix ds idx) A) (selected : nth_error ds idx = Some d) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tCoFix ds idx)) =
    Some (trans d.(dtype))) * typing Σ Γ (tCoFix ds idx) d.(dtype).
Proof.
  split; [now apply template_infer_trans_cofix|].
  eapply template_source_head_typing; [exact typed|]. now constructor.
Qed.

(** At recursive heads, one reader step suffices for every typed source.
    The selected declaration is recovered from typing, not supplied as an
    extra successful-lookup assumption. No body normalization is required. *)
Theorem template_fix_reader_total declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  {d : def sort term & (nth_error ds idx = Some d) *
    (forall n, (template_infer declarations universes (S n) (trans_local Γ) (trans (tFix ds idx)) =
      Some (trans d.(dtype))) * typing Σ Γ (tFix ds idx) d.(dtype))}.
Proof.
  destruct (inversion_tFix typed) as [d [context [guard [selected rest]]]].
  exists d. split; [exact selected|]. intro n. exact (template_fix_reader_sound declarations universes n typed selected).
Qed.

Theorem template_cofix_reader_total declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  {d : def sort term & (nth_error ds idx = Some d) *
    (forall n, (template_infer declarations universes (S n) (trans_local Γ) (trans (tCoFix ds idx)) =
      Some (trans d.(dtype))) * typing Σ Γ (tCoFix ds idx) d.(dtype))}.
Proof.
  destruct (inversion_tCoFix typed) as [d [context [guard [selected rest]]]].
  exists d. split; [exact selected|]. intro n. exact (template_cofix_reader_sound declarations universes n typed selected).
Qed.

End ReaderLeaves.

Section Binders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_product_retyping {Γ na sA sB readA readB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (read_domain : typing Σ Γ A (tSort readA))
  (read_codomain : typing Σ (Γ ,, vass na sA A) B (tSort readB)) :
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product readA readB)).
Proof.
  assert (judge : lift_typing typing Σ Γ (j_vass_s na A sA)).
  { split; [exact tt|]. exists sA. split; [exact domain|now split]. }
  pose proof (wfΓ := typing_wf_local domain).
  pose proof (old_wf := wf_sort_product (typing_wf_sort wfΣ domain) (typing_wf_sort wfΣ codomain)).
  pose proof (new_wf := wf_sort_product (typing_wf_sort wfΣ read_domain) (typing_wf_sort wfΣ read_codomain)).
  pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj domain read_domain).
  pose proof (codomain_sorts := sort_of_type_unique wfΣ hNorm hInj codomain read_codomain).
  eapply type_Cumul.
  - exact (type_Prod Σ Γ na A B sA sB judge codomain).
  - exact (type_Sort Σ Γ _ wfΓ new_wf).
  - apply cumul_Sort; [exact wfΓ|exact old_wf|exact new_wf|].
    now apply compare_sort_product'.
Qed.

Lemma template_lambda_retyping {Γ na sA sB sC A B C body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B)
  (inferred : typing Σ (Γ ,, vass na sA A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vass na sA A) body C) :
  typing Σ Γ (tLambda na sA sB A B body) (tProd na sA sC A C).
Proof.
  assert (judge : lift_typing typing Σ Γ (j_vass_s na A sA)).
  { split; [exact tt|]. exists sA. split; [exact domain|now split]. }
  pose proof (body_types := chain_conversion_at_sort wfΣ
    (typing_unique wfΣ _ body B C typed_body inferred_body) cached).
  pose proof (products := reconstructed_product_conversion wfΣ hInj hNorm
    domain domain relevance (cumul_Refl typing Σ Γ Conv A (tSort sA) domain) inferred body_types).
  pose proof (new_type := type_Prod Σ Γ na A C sA sC judge inferred).
  eapply type_Cumul.
  - exact (type_Lambda Σ Γ na A body B sA sB judge cached typed_body).
  - exact new_type.
  - apply cumul_Sym. eapply (conv_retarget (wfΣ := wfΣ)); [|exact new_type].
    now apply cumul_Sym.
Qed.

Lemma template_let_retyping {Γ na sA sB sC A B C a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B)
  (inferred : typing Σ (Γ ,, vdef na sA a A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vdef na sA a A) body C) :
  typing Σ Γ (tLetIn na sA a A body B) (subst0 [a] C).
Proof.
  assert (judge : lift_typing typing Σ Γ
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance)))).
  { split; [exact value|]. exists sA. split; [exact domain|now split]. }
  pose proof (subjects := reconstructed_let_conversion wfΣ hInj hNorm
    domain domain relevance (cumul_Refl typing Σ Γ Conv A (tSort sA) domain)
    (cumul_Refl typing Σ Γ Conv a A value) cached
    (cumul_Refl typing Σ _ Conv body B typed_body) inferred_body).
  pose proof (new_at_old := (cumul_typing wfΣ _ Conv _ _ _ subjects).2).
  pose proof (new_at_new := type_LetIn Σ Γ na a A body C sA sC judge inferred inferred_body).
  eapply typing_along_cumul_path.
  - exact (typing_unique_path wfΣ _ _ _ _ new_at_old new_at_new).
  - exact (type_LetIn Σ Γ na a A body B sA sB judge cached typed_body).
Qed.

(** The runtime result and its typing are proved together, from the smaller
    body's computation and typing. No equality with the cached type is needed. *)
Theorem template_product_reader_sound_step declarations universes n {Γ na sA sB readA readB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (read_domain : typing Σ Γ A (tSort readA))
  (read_codomain : typing Σ (Γ ,, vass na sA A) B (tSort readB))
  (found_domain : template_sort declarations universes n (trans_local Γ) (trans A) = Some readA)
  (found_codomain : template_sort declarations universes n (trans_local (Γ ,, vass na sA A))
    (trans B) = Some readB) :
  (template_infer declarations universes (S n) (trans_local Γ) (trans (tProd na sA sB A B)) =
    Some (trans (tSort (Sort.sort_of_product readA readB)))) *
  typing Σ Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product readA readB)).
Proof.
  split.
  - now apply template_infer_trans_product.
  - exact (template_product_retyping domain relevance codomain read_domain read_codomain).
Qed.

Theorem template_lambda_reader_sound_step declarations universes n {Γ na sA sB sC A B C body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B)
  (inferred : typing Σ (Γ ,, vass na sA A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vass na sA A) body C)
  (found : template_infer declarations universes n (trans_local (Γ ,, vass na sA A))
    (trans body) = Some (trans C)) :
  (template_infer declarations universes (S n) (trans_local Γ)
    (trans (tLambda na sA sB A B body)) = Some (trans (tProd na sA sC A C))) *
  typing Σ Γ (tLambda na sA sB A B body) (tProd na sA sC A C).
Proof.
  split.
  - now apply template_infer_trans_lambda.
  - exact (template_lambda_retyping domain relevance cached typed_body inferred inferred_body).
Qed.

Theorem template_let_reader_sound_step declarations universes n {Γ na sA sB sC A B C a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B)
  (inferred : typing Σ (Γ ,, vdef na sA a A) C (tSort sC))
  (inferred_body : typing Σ (Γ ,, vdef na sA a A) body C)
  (found : template_infer declarations universes n (trans_local (Γ ,, vdef na sA a A))
    (trans body) = Some (trans C)) :
  (template_infer declarations universes (S n) (trans_local Γ)
    (trans (tLetIn na sA a A body B)) = Some (trans (subst0 [a] C))) *
  typing Σ Γ (tLetIn na sA a A body B) (subst0 [a] C).
Proof.
  split.
  - now apply template_infer_trans_let.
  - exact (template_let_retyping domain relevance value cached typed_body inferred inferred_body).
Qed.

End Binders.

Section Applications.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Reading a different product for the same function changes the result
    type without changing the source application. Product injectivity supplies
    the cache comparisons; typing uniqueness transfers the resulting type. *)
Lemma template_application_retyping
  {Γ na na' sA sA' sB sB' A A' B B' f a}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B')) :
  typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B').
Proof.
  pose proof (agreed := reconstructed_application_conversion wfΣ hInj
    (cumul_Refl typing Σ Γ Conv f _ old_head)
    (cumul_Refl typing Σ Γ Conv a _ argument) new_head).
  destruct (cumul_typing wfΣ Γ Conv _ _ _ agreed) as [old_at_old new_at_old].
  assert (new_at_new : typing Σ Γ (tApp na' sA' sB' A' B' f a) (subst0 [a] B')).
  { eapply template_source_head_typing; [exact wfΣ|exact new_at_old|constructor]. }
  eapply typing_along_cumul_path; [|exact old_at_old].
  exact (typing_unique_path wfΣ _ _ _ _ new_at_old new_at_new).
Qed.
Theorem template_application_reader_sound_step declarations universes n
  {Γ na na' sA sA' sB sB' A A' B B' f a C}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B'))
  (read : template_infer declarations universes
    (if Ast.isApp (trans f) then S n else n) (trans_local Γ) (trans f) = Some (trans C))
  (exposed : template_whnf declarations universes n (trans_local Γ) (trans C) =
    Some (trans (tProd na' sA' sB' A' B'))) :
  (template_infer declarations universes (S n) (trans_local Γ)
    (trans (tApp na sA sB A B f a)) = Some (trans (subst0 [a] B'))) *
  typing Σ Γ (tApp na sA sB A B f a) (subst0 [a] B').
Proof.
  split.
  - now eapply template_infer_trans_application.
  - exact (template_application_retyping old_head argument new_head).
Qed.
End Applications.

(** The reader invariant includes the sort needed by later type-directed
    comparisons. Its witness is logical data used by this proof, not a value
    constructed by the executable bare reader. *)
Definition template_reader_success {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ t fuel : Type :=
  {C : term & {s : sort &
    (template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans C)) *
    (typing Σ Γ t C * typing Σ Γ C (tSort s))}}.

Definition template_sort_success {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ A fuel : Type :=
  {s : sort & (template_sort declarations universes fuel (trans_local Γ) (trans A) = Some s) *
    typing Σ Γ A (tSort s)}.

Section ReaderBounds.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_reader_success_intro declarations universes fuel {Γ t C} :
  template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans C) ->
  typing Σ Γ t C -> template_reader_success Σ declarations universes Γ t fuel.
Proof.
  intros found typed. destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
  exists C, s. exact (found, (typed, sorted)).
Qed.

Theorem template_sort_reader_eventually declarations universes {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  eventually (template_reader_success Σ declarations universes Γ (tSort s)).
Proof.
  exists 1. intros [|n] enough; [lia|].
  destruct (template_sort_reader_sound wfΣ declarations universes n typed) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Lemma template_typed_rel_lookup {Γ i A} (typed : typing Σ Γ (tRel i) A) :
  {d : context_decl & nth_error Γ i = Some d}.
Proof.
  destruct (typing_head_chain typed) as [C [head chain]].
  depelim head. eexists; eassumption.
Qed.

Theorem template_rel_reader_eventually declarations universes {Γ i A}
  (typed : typing Σ Γ (tRel i) A) :
  eventually (template_reader_success Σ declarations universes Γ (tRel i)).
Proof.
  destruct (template_typed_rel_lookup typed) as [d selected].
  exists 1. intros [|n] enough; [lia|].
  destruct (template_rel_reader_sound wfΣ declarations universes n typed selected) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Theorem template_fix_reader_eventually declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  eventually (template_reader_success Σ declarations universes Γ (tFix ds idx)).
Proof.
  destruct (template_fix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists 1. intros [|n] enough; [lia|]. destruct (complete n) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Theorem template_cofix_reader_eventually declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  eventually (template_reader_success Σ declarations universes Γ (tCoFix ds idx)).
Proof.
  destruct (template_cofix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists 1. intros [|n] enough; [lia|]. destruct (complete n) as [found result].
  exact (template_reader_success_intro declarations universes (S n) found result).
Qed.

Context (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem template_lambda_reader_eventually declarations universes {Γ na sA sB A B body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B) :
  eventually (template_reader_success Σ declarations universes (Γ ,, vass na sA A) body) ->
  eventually (template_reader_success Σ declarations universes Γ (tLambda na sA sB A B body)).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [C [sC [found [body_typed inferred]]]].
  destruct (template_lambda_reader_sound_step wfΣ hInj hNorm declarations universes n
    domain relevance cached typed_body inferred body_typed found) as [read result].
  exact (template_reader_success_intro declarations universes (S n) read result).
Qed.

Theorem template_let_reader_eventually declarations universes {Γ na sA sB A B a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B) :
  eventually (template_reader_success Σ declarations universes (Γ ,, vdef na sA a A) body) ->
  eventually (template_reader_success Σ declarations universes Γ (tLetIn na sA a A body B)).
Proof.
  intros [bound complete]. exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [C [sC [found [body_typed inferred]]]].
  destruct (template_let_reader_sound_step wfΣ hInj hNorm declarations universes n
    domain relevance value cached typed_body inferred body_typed found) as [read result].
  exact (template_reader_success_intro declarations universes (S n) read result).
Qed.

Theorem template_product_reader_eventually declarations universes {Γ na sA sB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB)) :
  eventually (template_sort_success Σ declarations universes Γ A) ->
  eventually (template_sort_success Σ declarations universes (Γ ,, vass na sA A) B) ->
  eventually (template_reader_success Σ declarations universes Γ (tProd na sA sB A B)).
Proof.
  intros left right. destruct (eventually_pair _ _ left right) as [bound complete].
  exists (S bound). intros [|n] enough; [lia|].
  destruct (complete n ltac:(lia)) as [[readA [foundA typedA]] [readB [foundB typedB]]].
  destruct (template_product_reader_sound_step wfΣ hInj hNorm declarations universes n
    domain relevance codomain typedA typedB foundA foundB) as [read result].
  exact (template_reader_success_intro declarations universes (S n) read result).
Qed.

End ReaderBounds.

(** Completeness fixes the inferred type before choosing a budget. A witness
    allowed to vary with the budget would not provide a uniform normalization
    bound for the subsequent sort reader. *)
Definition template_reader_complete {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ t : Type :=
  {C : term & (typing Σ Γ t C) *
    eventually (fun fuel => template_infer declarations universes fuel
      (trans_local Γ) (trans t) = Some (trans C))}.

Definition template_sort_complete {cf : checker_flags} (Σ : global_env_ext)
  declarations universes Γ A : Type :=
  {s : sort & (typing Σ Γ A (tSort s)) *
    eventually (fun fuel => template_sort declarations universes fuel
      (trans_local Γ) (trans A) = Some s)}.

Section StableReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_reader_complete_success declarations universes Γ t :
  template_reader_complete Σ declarations universes Γ t ->
  eventually (template_reader_success Σ declarations universes Γ t).
Proof.
  intros [C [typed [bound complete]]]. exists bound. intros fuel enough.
  exact (template_reader_success_intro wfΣ declarations universes fuel (complete fuel enough) typed).
Qed.

Lemma template_sort_complete_success declarations universes Γ A :
  template_sort_complete Σ declarations universes Γ A ->
  eventually (template_sort_success Σ declarations universes Γ A).
Proof.
  intros [s [typed [bound complete]]]. exists bound. intros fuel enough.
  exists s. exact (complete fuel enough, typed).
Qed.

(** The head evaluator's recursive simulation supplies both its computation
    and the conversion of the fixed inferred type to a sort. Neither witness
    depends on the budget subsequently chosen by the caller. *)
Lemma template_sort_complete_from_reader declarations universes Γ A C s r
  (typed : typing Σ Γ A C)
  (converted : cumulSpec0 typing Σ Γ Conv C (tSort s) (tSort r)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tSort s))) ->
  template_sort_complete Σ declarations universes Γ A.
Proof.
  intros reader head. exists s. split.
  - eapply type_Cumul; [exact typed| |exact converted].
    exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
  - destruct (eventually_pair _ _ reader head) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    destruct (complete fuel ltac:(lia)) as [read exposed].
    rw template_sort_next read exposed. reflexivity.
Qed.

Theorem template_rel_reader_complete declarations universes {Γ i A}
  (typed : typing Σ Γ (tRel i) A) :
  template_reader_complete Σ declarations universes Γ (tRel i).
Proof.
  destruct (template_typed_rel_lookup typed) as [d selected].
  exists (lift (S i) 0 d.(decl_type)). split.
  - exact (template_rel_reader_sound wfΣ declarations universes 0 typed selected).2.
  - exists 1. intros [|n] enough; [lia|]. now apply template_infer_trans_rel.
Qed.

Theorem template_sort_reader_complete declarations universes {Γ s A}
  (typed : typing Σ Γ (tSort s) A) :
  template_reader_complete Σ declarations universes Γ (tSort s).
Proof.
  exists (tSort (Sort.super s)). split.
  - exact (template_sort_reader_sound wfΣ declarations universes 0 typed).2.
  - exists 1. intros [|n] enough; [lia|]. reflexivity.
Qed.

Theorem template_fix_reader_complete declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tFix ds idx) A) :
  template_reader_complete Σ declarations universes Γ (tFix ds idx).
Proof.
  destruct (template_fix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists d.(dtype). split; [exact (complete 0).2|].
  exists 1. intros [|n] enough; [lia|]. exact (complete n).1.
Qed.

Theorem template_cofix_reader_complete declarations universes {Γ ds idx A}
  (typed : typing Σ Γ (tCoFix ds idx) A) :
  template_reader_complete Σ declarations universes Γ (tCoFix ds idx).
Proof.
  destruct (template_cofix_reader_total wfΣ declarations universes typed) as [d [selected complete]].
  exists d.(dtype). split; [exact (complete 0).2|].
  exists 1. intros [|n] enough; [lia|]. exact (complete n).1.
Qed.

Context (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Theorem template_application_reader_complete declarations universes
  {Γ na na' sA sA' sB sB' A A' B B' f a C}
  (old_head : typing Σ Γ f (tProd na sA sB A B))
  (argument : typing Σ Γ a A)
  (new_head : typing Σ Γ f (tProd na' sA' sB' A' B')) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tProd na' sA' sB' A' B'))) ->
  template_reader_complete Σ declarations universes Γ (tApp na sA sB A B f a).
Proof.
  intros [reader_bound reader] [head_bound head].
  exists (subst0 [a] B'). split.
  - exact (template_application_retyping wfΣ hInj old_head argument new_head).
  - exists (S (Nat.max reader_bound head_bound)). intros [|fuel] enough; [lia|].
    apply (@template_infer_trans_application declarations universes fuel
      Γ na sA sB A B f a C na' sA' sB' A' B').
    + apply reader. destruct (Ast.isApp (trans f)); lia.
    + apply head. lia.
Qed.

Theorem template_lambda_reader_complete declarations universes {Γ na sA sB A B body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (cached : typing Σ (Γ ,, vass na sA A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vass na sA A) body B) :
  template_reader_complete Σ declarations universes (Γ ,, vass na sA A) body ->
  template_reader_complete Σ declarations universes Γ (tLambda na sA sB A B body).
Proof.
  intros [C [body_typed complete]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) body_typed) as [sC inferred].
  exists (tProd na sA sC A C). split.
  - exact (template_lambda_retyping wfΣ hInj hNorm domain relevance cached typed_body inferred body_typed).
  - now apply template_infer_lambda_eventually.
Qed.

Theorem template_let_reader_complete declarations universes {Γ na sA sB A B a body}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (value : typing Σ Γ a A)
  (cached : typing Σ (Γ ,, vdef na sA a A) B (tSort sB))
  (typed_body : typing Σ (Γ ,, vdef na sA a A) body B) :
  template_reader_complete Σ declarations universes (Γ ,, vdef na sA a A) body ->
  template_reader_complete Σ declarations universes Γ (tLetIn na sA a A body B).
Proof.
  intros [C [body_typed complete]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) body_typed) as [sC inferred].
  exists (subst0 [a] C). split.
  - exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached typed_body inferred body_typed).
  - now apply template_infer_let_eventually.
Qed.

Theorem template_product_reader_complete declarations universes {Γ na sA sB A B}
  (domain : typing Σ Γ A (tSort sA)) (relevance : isSortRel sA na.(binder_relevance))
  (codomain : typing Σ (Γ ,, vass na sA A) B (tSort sB)) :
  template_sort_complete Σ declarations universes Γ A ->
  template_sort_complete Σ declarations universes (Γ ,, vass na sA A) B ->
  template_reader_complete Σ declarations universes Γ (tProd na sA sB A B).
Proof.
  intros [readA [typedA completeA]] [readB [typedB completeB]].
  exists (tSort (Sort.sort_of_product readA readB)). split.
  - exact (template_product_retyping wfΣ hInj hNorm domain relevance codomain typedA typedB).
  - now apply template_infer_product_eventually.
Qed.
End StableReaders.
