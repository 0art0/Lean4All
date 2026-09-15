(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICRecordEta
  PCUICAlgoConvHybridRecord PCUICAlgoConvHybridReduction
  PCUICAlgoConvHybridCase PCUICNormal PCUICNormalSound PCUICNormalHeadSound.

Local Open Scope type_scope.
Set Default Goal Selector "!".

(** These examples check the proved fragments without [HybridHeadSound],
    [DeepTypeComparisonSound], or the record-telescope hypotheses. As in the
    operational examples, source typings and finite normalizations are inputs. *)
Section SoundnessExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

(** The source types may reduce, and the universe expressions need only be
    equal under the environment's constraints. *)
Example deep_universe_comparison_is_sound A B s u v :
  deep_type Σ Γ A (nfSort (sType u)) s ->
  deep_type Σ Γ B (nfSort (sType v)) s -> eq_sort Σ (sType u) (sType v) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB he.
  eapply deep_type_atomic_comparison_sound;
    [exact hA|exact hB|reflexivity|reflexivity|].
  cbn [normal_form_eqb]. now apply normal_sort_eqb_spec.
Qed.

(** Eta still compares applications to a fresh variable. Here those bodies
    normalize to that variable, at a potentially dependent codomain; no
    syntactic-lambda restriction or equality of chosen sorting levels is used. *)
Example eta_from_deep_variable_bodies na f g A B nB mB s s' :
  lift_typing typing Σ Γ (j_vass na A) ->
  typing Σ Γ f (tProd na A B) -> typing Σ Γ g (tProd na A B) ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) (nfRel 0) B nB s ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 g) (tRel 0)) (nfRel 0) B mB s' ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na A B).
Proof.
  intros hj hf hg hfn hgn. eapply cumul_η_fun; [exact hj|exact hf|exact hg|].
  eapply deep_normal_atomic_comparison_sound;
    [exact hfn|exact hgn|reflexivity|reflexivity|reflexivity].
Qed.

(** Erasure justifies comparison of a beta-redex proof without using the
    outstanding beta-conversion lemma or evaluating that proof. *)
Example erased_beta_proof_comparison_is_sound na A b a u P nP :
  typing Σ Γ (tApp (tLambda na A b) a) P -> typing Σ Γ u P ->
  deep_type Σ Γ P nP sProp ->
  cumulSpec0 typing Σ Γ Conv (tApp (tLambda na A b) a) u P.
Proof.
  intros ht hu hP. eapply deep_normal_proof_comparison_sound.
  - exact (dn_normal_irrel Σ Γ _ P nP ht hP).
  - exact (dn_normal_irrel Σ Γ _ P nP hu hP).
Qed.

(** Both the operational step and its declarative justification on a proof
    variable, with no general deep-comparison premise. *)
Example irrelevant_case_variable_guard_is_sound ci p brs
    (d : irrelevant_case_data Σ Γ ci p (tRel 0) brs) ps k
    (hcase : irrelevant_case_spec_data d ps)
    (hl : deep_type Σ (ic_context d) (ic_left d) (nfRel k) d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) (nfRel k) d.(ic_sort)) :
  PCUICNormal.whred1 Σ Γ (tCase ci p (tRel 0) brs) (ic_reduct d) *
  cumulSpec0 typing Σ Γ Conv (tCase ci p (tRel 0) brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) (tRel 0)).
Proof.
  split; [exact (irrelevant_case_equal d hl hr)|].
  eapply hybrid_iota_irrel_atomic_spec with (wfΣ := wfΣ);
    [exact hcase|exact hl|exact hr|reflexivity|reflexivity|].
  apply normal_form_eqb_refl.
Qed.

(** The record proof's new congruence walk really crosses a let entry.
    The old generic [conv_spine] has no constructor for this case. *)
Example application_congruence_through_let na v V T s nb A B f g a a' :
  lift_typing typing Σ Γ (j_vdef na v V) ->
  typing Σ (Γ ,, vdef na v V) T (tSort s) ->
  T {0 := v} = tProd nb A B ->
  typing Σ Γ f (tLetIn na v V T) -> typing Σ Γ a A ->
  cumulSpec0 typing Σ Γ Conv f g (tLetIn na v V T) ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (tApp f a) (tApp g a') (B {0 := a}).
Proof.
  intros hj hT eT hf ha hfg haa'.
  change (cumulSpec0 typing Σ Γ Conv (mkApps f [a]) (mkApps g [a']) (B {0 := a})).
  eapply cumulSpec_mkApps_telescope with (typs := [A]); [|exact hf| | |exact hfg].
  - eapply pt_letin; [exact hj|exact hT|]. rewrite eT. apply pt_prod, pt_nil.
  - constructor; [intro; exact ha|constructor].
  - constructor; [exact haa'|constructor].
Qed.
End SoundnessExamples.

Section FurtherSoundnessExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ : context}.

(** Sources may reduce before reaching the opaque constant, and instances
    are compared semantically rather than by equality of their encodings. *)
Example deep_opaque_constant_comparison_is_sound A B c u v s :
  deep_type Σ Γ A (nfConst c (normal_instance u)) s ->
  deep_type Σ Γ B (nfConst c (normal_instance v)) s ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB huv.
  eapply deep_type_head_comparison_sound; [exact hA|exact hB| | |].
  - cbn [normal_head_atom]. now rewrite read_normal_instance_encode.
  - cbn [normal_head_atom]. now rewrite read_normal_instance_encode.
  - cbn [normal_form_eqb]. rewrite eqb_refl. cbn.
    now apply normal_instance_eqb_spec.
Qed.

(** A singleton match on a proof variable can compare guard types that
    normalize to an unapplied inductive such as Nat. No general deep
    soundness or head-reduction soundness hypothesis is needed. *)
Example irrelevant_case_inductive_guard_is_sound ci p brs
    (d : irrelevant_case_data Σ Γ ci p (tRel 0) brs) ps i u v
    (hcase : irrelevant_case_spec_data d ps)
    (hl : deep_type Σ (ic_context d) (ic_left d)
      (nfInd i (normal_instance u) nfNil) d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d)
      (nfInd i (normal_instance v) nfNil) d.(ic_sort))
    (huv : cmp_universe_instance (compare_universe Σ Conv) u v) :
  cumulSpec0 typing Σ Γ Conv (tCase ci p (tRel 0) brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) (tRel 0)).
Proof.
  eapply hybrid_iota_irrel_head_spec with (wfΣ := wfΣ);
    [exact hcase|exact hl|exact hr| | |].
  - cbn [normal_head_atom]. now rewrite read_normal_instance_encode.
  - cbn [normal_head_atom]. now rewrite read_normal_instance_encode.
  - cbn [normal_form_eqb]. rewrite eqb_refl, andb_true_r. cbn.
    now apply normal_instance_eqb_spec.
Qed.

(** The guard may reduce to dependent products with different raw domains.
    Both codomains normalize to the bound type variable, each in its own
    context. The proof must transport between those contexts. *)
Example irrelevant_case_dependent_product_guard_is_sound ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) ps na na' A A' B B' s1 s2 q
    (hcase : irrelevant_case_spec_data d ps)
    (hs : d.(ic_sort) = Sort.sort_of_product s1 s2)
    (hrel : isSortRel s1 na.(binder_relevance)) (hnames : eq_binder_annot na na')
    (hl : normal_derivation Σ
      (nj_red_type (ic_context d) (ic_left d) (tProd na A B) d.(ic_sort)))
    (hr : normal_derivation Σ
      (nj_red_type (ic_context d) (ic_right d) (tProd na' A' B') d.(ic_sort)))
    (hA : deep_type Σ (ic_context d) A (nfSort q) s1)
    (hA' : deep_type Σ (ic_context d) A' (nfSort q) s1)
    (hB : deep_type Σ (ic_context d ,, vass na A) B (nfRel 0) s2)
    (hB' : deep_type Σ (ic_context d ,, vass na' A') B' (nfRel 0) s2) :
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) c).
Proof.
  apply (hybrid_iota_irrel_spec_guard d ps hcase).
  eapply deep_red_type_comparison_sound; [exact hl|exact hr|]. rewrite hs.
  eapply deep_product_head_components_sound;
    [exact hrel|exact hA|exact hA'|exact hB|exact hB'|
     reflexivity|reflexivity|reflexivity|reflexivity|].
  unfold eq_binder_annot in hnames. rewrite hnames. apply normal_form_eqb_refl.
Qed.

(** The new projection side condition matches the typing rule exactly.
    The projection's source typing is reconstructed from its deep neutral
    derivation, not supplied as a premise. *)
Example deep_neutral_projection_has_source_typing p c u args md id cd pd sr sf nr ns nc :
  declared_projection Σ p md id cd pd -> #|args| = md.(ind_npars) ->
  PCUICNormal.whne Σ Γ (tProj p c) ->
  deep_type Σ Γ (mkApps (tInd p.(proj_ind) u) args) nr sr ->
  deep_type Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) ns sf ->
  normal_derivation Σ (nj_neutral Γ c nc (mkApps (tInd p.(proj_ind) u) args) sr) ->
  typing Σ Γ (tProj p c) (subst0 (c :: List.rev args) pd.(proj_type)@[u]).
Proof.
  intros hd hn hw ht hf hc. eapply deep_neutral_typing.
  exact (dn_neutral_proj Σ Γ p c u args md id cd pd sr sf nr ns nc hd hn hw ht hf hc).
Qed.

(** Source typing is recovered for any normal-form output, after reducing
    the expected type to a potentially different term. *)
Example deep_normal_source_typing_survives_type_reduction t t' A A' n nA s
    (hA : normal_derivation Σ (nj_red_type Γ A A' s))
    (ht : normal_derivation Σ (nj_red_term Γ t t' A' s))
    (hn : deep_normal_whnf Σ Γ t' n A' nA s) (hs : Sort.is_prop s = false) :
  typing Σ Γ t A.
Proof.
  exact (snd (deep_normal_typing _ _ _ _ _ _
    (dn_normal_red Σ Γ t A t' A' s n nA hA ht hn hs))).
Qed.

(** Unlike the earlier eta example, the two functions are supplied at
    different product types. Both their binder contexts and their body types
    must be converted before comparing the fresh-variable applications. *)
Example eta_converts_domains_and_body_types na na' f g A A' B B' s1 s2 q
    (hrel : isSortRel s1 na.(binder_relevance)) (hnames : eq_binder_annot na na')
    (tf : typing Σ Γ f (tProd na A B)) (tg : typing Σ Γ g (tProd na' A' B'))
    (hA : deep_type Σ Γ A (nfSort q) s1)
    (hA' : deep_type Σ Γ A' (nfSort q) s1)
    (hB : deep_type Σ (Γ ,, vass na A) B (nfSort q) s2)
    (hB' : deep_type Σ (Γ ,, vass na' A') B' (nfSort q) s2)
    (hf : deep_normal Σ (Γ ,, vass na A)
      (tApp (lift0 1 f) (tRel 0)) (nfRel 0) B (nfSort q) s2)
    (hg : deep_normal Σ (Γ ,, vass na' A')
      (tApp (lift0 1 g) (tRel 0)) (nfRel 0) B' (nfSort q) s2) :
  cumulSpec0 typing Σ Γ Conv f g (tProd na A B).
Proof.
  eapply deep_eta_head_components_sound; try eassumption; try reflexivity.
  unfold eq_binder_annot in hnames. rewrite hnames. apply normal_form_eqb_refl.
Qed.
End FurtherSoundnessExamples.
