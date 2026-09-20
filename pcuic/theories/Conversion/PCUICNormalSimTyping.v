(* Distributed under the terms of the MIT license. *)
(** Typing facts used by the simulation between related closures.

   The simulation keeps the typing of the term that steps. From it, and from
   uniqueness of types with Property 1, it reads the facts that the closure
   relation does not store: a term that has a product type has no type
   without a product weak-head normal form, and an argument is typed at the
   domain of any product type of its function. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin
  PCUICValidityFull PCUICSubstitution PCUICWeakeningTyp PCUICEquality PCUICUnivSubstitutionTyp
  PCUICValidityProj PCUICProjTypeValid PCUICProjFieldSort.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet PCUICNormalInjectivity PCUICNormalComplete
  PCUICDeepTypeJoin PCUICValueShape PCUICNormalInst PCUICNormalClosure PCUICNormalSim
  PCUICNormalUnivDet PCUICNormalSpine PCUICAlgoConvCompleteness.

From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The principal sort of a product. *)
Lemma inversion_Prod_principal {cf : checker_flags} {Σ : global_env_ext} {Γ na A B T} :
  typing Σ Γ (tProd na A B) T ->
  ∑ s1 s2, typing Σ Γ A (tSort s1) × typing Σ (Γ ,, vass na A) B (tSort s2) ×
    typing Σ Γ (tProd na A B) (tSort (Sort.sort_of_product s1 s2)).
Proof.
  intro H. depind H.
  - clear X IHtyping. exists s1, s2. pose proof l as l'.
    destruct l' as (_ & s & hA & es & _). cbn in hA, es. subst s.
    exact (hA, (H, type_Prod _ _ _ _ _ _ _ l H)).
  - eauto.
Qed.

(** The canonical typing of a sort. *)
Lemma sort_typing_canon {cf : checker_flags} {Σ : global_env_ext} {Γ s T} :
  typing Σ Γ (tSort s) T -> typing Σ Γ (tSort s) (tSort (Sort.super s)).
Proof.
  intro H. depind H.
  - now apply type_Sort.
  - eauto.
Qed.

(** The principal type of an abstraction. *)
Lemma inversion_Lambda_principal {cf : checker_flags} {Σ : global_env_ext} {Γ na A b T} :
  typing Σ Γ (tLambda na A b) T -> ∑ B, typing Σ Γ (tLambda na A b) (tProd na A B).
Proof.
  intro H. depind H.
  - eexists. now eapply type_Lambda.
  - eauto.
Qed.

Section SimTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).

Local Abbreviation spec Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Let hTest := @irrelevant_case_test_consistent cf Σ wfΣ.
Let hAgree : DeepTypeAgree Σ := deep_type_agree hTest hInj gaps htel.

(** The head of a typed spine is typed. *)
Lemma typing_mkApps_head {Γ l} : forall {h T}, typing Σ Γ (mkApps h l) T -> ∑ A, typing Σ Γ h A.
Proof using wfΣ.
  induction l as [|a l IH]; intros h T ht; [now exists T|].
  destruct (IH _ _ ht) as [A hA].
  destruct (inversion_App hA) as (na & D & C & hf & _). now eexists.
Qed.

(** If one type of a term reduces to a product, so does any other, with
    convertible domains and codomains. *)
Lemma product_type_unique {Γ T A B na D C} :
  typing Σ Γ T A -> typing Σ Γ T B -> whred Σ Γ A (tProd na D C) ->
  ∑ na' D' C', whred Σ Γ B (tProd na' D' C') × eq_binder_annot na na' ×
    (∑ s, spec Γ D D' (tSort s)) × (∑ s, spec (Γ ,, vass na D) C C' (tSort s)).
Proof using wfΣ norm hInj gaps htel.
  intros hA hB r.
  destruct (hAgree Γ T T A B A hA hB (cumul_Refl typing Σ Γ Conv T A hA)) as [S c].
  destruct (conv_agree_deep hInj gaps c) as (X' & Y' & rX & wX & rY & wY & ag).
  pose proof (deep_whnf_unique_det rX wX r (dn_whnf_prod Σ Γ na D C)) as ->.
  destruct (deep_product_agreement_left ag) as (na' & D' & C' & [[[-> ena] hD] hC]).
  exists na', D', C'. exact (rY, (ena, (hD, hC))).
Qed.

(** Two weak-head normal types of one term have the same former. *)
Lemma whnf_types_agree {Γ t A B} :
  typing Σ Γ t A -> typing Σ Γ t B -> whnf Σ Γ A -> whnf Σ Γ B ->
  deep_type_ctor_agree Σ Γ Conv A B.
Proof using wfΣ norm hInj gaps htel.
  intros hA hB wA wB.
  destruct (hAgree Γ t t A B A hA hB (cumul_Refl typing Σ Γ Conv t A hA)) as [S c].
  destruct (conv_agree_deep hInj gaps c) as (X' & Y' & rX & wX & rY & wY & ag).
  pose proof (whnf_red_self hTest wA rX) as e. pose proof (whnf_red_self hTest wB rY) as e'.
  now subst.
Qed.

(** A term whose type is a sort or a product does not inhabit an inductive
    type: a sort, a product and an abstraction are not normalized by the
    record rule. *)
Lemma not_in_inductive {Γ t i u args P} :
  typing Σ Γ t (mkApps (tInd i u) args) -> typing Σ Γ t P ->
  (∑ s, P = tSort s) + (∑ na A B, P = tProd na A B) -> False.
Proof using wfΣ norm hInj gaps htel.
  intros hI hP hs.
  assert (wP : whnf Σ Γ P).
  { destruct hs as [[s ->]|(na & A & B & ->)]; [apply dn_whnf_sort|apply dn_whnf_prod]. }
  pose proof (whnf_types_agree hI hP (dn_whnf_ind Σ Γ i u args) wP) as ag.
  destruct hs as [[s ->]|(na & A & B & ->)]; inversion ag; subst; try solve [solve_discr].
  all: match goal with hne : whne _ _ (mkApps (tInd _ _) _) |- _ =>
    pose proof (deep_whne_not_whnf_former hne) as e; rw head_mkApps in e; discriminate e end.
Qed.

Lemma sort_not_in_inductive {Γ s i u args} :
  typing Σ Γ (tSort s) (mkApps (tInd i u) args) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro h. eapply (not_in_inductive h (sort_typing_canon h)). left. now eexists.
Qed.

Lemma prod_not_in_inductive {Γ na A B i u args} :
  typing Σ Γ (tProd na A B) (mkApps (tInd i u) args) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro h. destruct (inversion_Prod_principal h) as (s1 & s2 & _ & _ & hp).
  eapply (not_in_inductive h hp). left. now eexists.
Qed.

Lemma lambda_not_in_inductive {Γ na A b i u args} :
  typing Σ Γ (tLambda na A b) (mkApps (tInd i u) args) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro h. destruct (inversion_Lambda_principal h) as [B hp].
  eapply (not_in_inductive h hp). right. now eexists _, _, _.
Qed.

(** What the simulation knows of the term that steps: it is relevant, and its
    type has no weak-head normal form with an eta rule, neither a product nor
    a record type. At such a type the head of a term is not determined by
    its normal form, so the term is only analysed once eliminated. The
    record condition is the side condition of [dn_normal_neutral]. *)
Definition rigid_at (Γ : context) (T : term) : Type :=
  ∑ A s, typing Σ Γ T A × typing Σ Γ A (tSort s) × (Sort.is_prop s = false) ×
    (forall na D C, whred Σ Γ A (tProd na D C) -> False) ×
    (forall i u args mdecl idecl, whred Σ Γ A (mkApps (tInd i u) args) ->
      declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = []).

Lemma rigid_typing {Γ T} : rigid_at Γ T -> ∑ A, typing Σ Γ T A.
Proof using Type. intros (A & s & hA & _). now exists A. Qed.

Lemma rigid_not_product {Γ T B na D C} :
  rigid_at Γ T -> typing Σ Γ T B -> whred Σ Γ B (tProd na D C) -> False.
Proof using wfΣ norm hInj gaps htel.
  intros (A & s & hA & _ & _ & hn & _) hB r.
  destruct (product_type_unique hB hA r) as (na' & D' & C' & r' & _).
  exact (hn _ _ _ r').
Qed.

(** The argument of a typed application is typed at the domain of any
    product type of the function. *)
Lemma app_arg_typing {Γ f a T G na D C} :
  typing Σ Γ (tApp f a) T -> typing Σ Γ f G -> whred Σ Γ G (tProd na D C) ->
  typing Σ Γ a D.
Proof using wfΣ norm hInj gaps htel.
  intros hT hG r.
  destruct (inversion_App hT) as (na0 & D0 & C0 & hf & ha & _).
  destruct (product_type_unique hG hf r) as (na' & D' & C' & r' & _ & [s hD] & _).
  pose proof (whred_tProd r') as e. injection e as -> -> ->.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hD) as [hDs _].
  eapply type_Cumul; [exact ha|exact hDs|].
  eapply cumulSpec0_change_pb. exact (cumul_Sym typing Σ Γ Conv _ _ _ hD).
Qed.

(** Applying a proof gives a proof. *)
Lemma proof_app {Γ p a T} :
  proof_at Σ Γ p -> typing Σ Γ (tApp p a) T -> proof_at Σ Γ (tApp p a).
Proof using wfΣ norm hInj gaps htel.
  intros (P & hp & hP) hT.
  destruct (inversion_App hT) as (na & D & C & hf & ha & _).
  destruct (validity_sort_full hf) as [s0 hΠ].
  destruct (hAgree Γ p p P _ P hp hf (cumul_Refl typing Σ Γ Conv p P hp)) as [S c].
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ S c hP s0 hΠ) as e0.
  destruct s0; try discriminate e0.
  destruct (inversion_Prod_principal hΠ) as (s1 & s2 & hD & hC & hΠ').
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ _
    (cumul_Refl typing Σ Γ Conv _ _ hΠ) hΠ _ hΠ') as e2.
  assert (s2 = sProp) as -> by (destruct s2, s1; try discriminate e2; reflexivity).
  exists (C {0 := a}). split.
  - exact (type_App Σ Γ p na D C sProp a hΠ hf ha).
  - exact (substitution0 hC ha).
Qed.

(** No type of the term that steps is a record type. *)
Lemma rigid_not_record {Γ T B i u args mdecl idecl} :
  rigid_at Γ T -> typing Σ Γ T B -> whred Σ Γ B (mkApps (tInd i u) args) ->
  declared_inductive Σ i mdecl idecl -> idecl.(ind_projs) = [].
Proof using wfΣ norm hInj gaps htel.
  intros (A & s & hA & _ & _ & _ & hr) hB r hd.
  destruct (hAgree Γ T T A B A hA hB (cumul_Refl typing Σ Γ Conv T A hA)) as [S c].
  destruct (conv_agree_deep hInj gaps c) as (X' & Y' & rX & wX & rY & wY & ag).
  pose proof (deep_whnf_unique_det rY wY r (dn_whnf_ind Σ Γ i u args)) as ->.
  inversion ag; subst; try solve [solve_discr].
  - match goal with e : mkApps (tInd _ _) _ = mkApps (tInd i u) args |- _ =>
      pose proof e as e0; apply (f_equal head) in e0; rw !head_mkApps in e0; cbn in e0;
      injection e0 as -> _ end.
    eapply hr; [exact rX|exact hd].
  - match goal with hne : whne _ _ (mkApps (tInd _ _) _) |- _ =>
      pose proof (deep_whne_not_whnf_former hne) as e; rw head_mkApps in e; discriminate e end.
Qed.

Lemma proof_mkApps {Γ l} : forall {p T},
  proof_at Σ Γ p -> typing Σ Γ (mkApps p l) T -> proof_at Σ Γ (mkApps p l).
Proof using wfΣ norm hInj gaps htel.
  induction l as [|a l IH]; intros p T hp hT; [exact hp|].
  cbn in hT |- *. destruct (typing_mkApps_head hT) as [A hA].
  exact (IH _ _ (proof_app hp hA) hT).
Qed.

(** The head of a typed stack is typed. *)
Lemma typing_zip_head {Γ π} : forall {h T}, typing Σ Γ (zip h π) T -> ∑ A, typing Σ Γ h A.
Proof using wfΣ.
  induction π as [|f π IH]; intros h T ht; [now exists T|].
  cbn in ht. destruct (IH _ _ ht) as [A hA]. destruct f as [a|p]; cbn in hA.
  - destruct (inversion_App hA) as (na & D & C & hf & _). now eexists.
  - destruct (PCUICIotaTyping.inversion_Proj hA) as (u & md & id & cd & pd & args & _ & hc & _).
    now eexists.
Qed.

(** A projection of a proof is a proof: a record with projections eliminates
    into any sort ([on_projs_elim]), so a propositional one has propositional
    fields ([projection_type_prop]). *)
Definition ProofProjObligation : Type :=
  forall Γ p c T, proof_at Σ Γ c -> typing Σ Γ (tProj p c) T -> proof_at Σ Γ (tProj p c).

(** The sort of an applied inductive type is a proposition exactly when the
    declared sort is. *)
Lemma ind_sort_prop {Γ i u args mdecl idecl S} :
  declared_inductive Σ i mdecl idecl -> typing Σ Γ (mkApps (tInd i u) args) (tSort S) ->
  Sort.is_prop S = Sort.is_prop idecl.(ind_sort).
Proof using wfΣ norm hInj gaps.
  intros hd ht.
  pose proof (PCUICDeepTypeJoin.chain_sort_compare_deep hTest hInj gaps Γ _ _
    (PCUICDeepTypeJoin.ind_app_sort_chain_deep hTest hInj gaps hd ht)) as e.
  cbn in e. apply (normal_sort_eqb_spec Σ) in e.
  change (normal_sort_eqb Σ (subst_instance_sort u (ind_sort idecl)) S = true) in e.
  transitivity (Sort.is_prop (subst_instance_sort u (ind_sort idecl)));
    [|apply PCUICUnivSubstitutionConv.is_prop_subst_instance_univ].
  revert e. generalize (subst_instance_sort u (ind_sort idecl)) as X. intros X e.
  destruct (Sort.is_prop S) eqn:q.
  - destruct S; try discriminate q. now rw (normal_sort_eqb_prop_r e).
  - destruct (Sort.is_prop X) eqn:q'; [|reflexivity].
    destruct X; try discriminate q'.
    rw (normal_sort_eqb_prop_l e) in q. discriminate q.
Qed.

Theorem proof_proj (hCtorLF : ctor_args_let_free Σ) : ProofProjObligation.
Proof using wfΣ norm hInj gaps htel.
  intros Γ p c T (P & hc & hP) hT.
  destruct (PCUICIotaTyping.inversion_Proj hT)
    as (u & mdecl & idecl & cdecl & pdecl & args & hd & hcR & hlen & (sF & hF) & _).
  (* the record type is a proposition *)
  destruct (validity_sort_full hcR) as [s0 hR].
  destruct (hAgree Γ c c P _ P hc hcR (cumul_Refl typing Σ Γ Conv c P hc)) as [S cPR].
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ S cPR hP s0 hR) as e0.
  pose proof (ind_sort_prop (proj1 (proj1 hd)) hR) as e1.
  assert (hsort : idecl.(ind_sort) = sProp).
  { destruct s0; try discriminate e0. cbn in e1.
    destruct (ind_sort idecl); try discriminate e1; reflexivity. }
  (* so is the field type *)
  pose proof (hPT := projection_type_prop (wfΣ := wfΣ) (hCtorLF _ _ _ _ _ (proj1 hd)) hd hsort).
  destruct (@deep_ind_params_subslet cf Σ wfΣ norm Γ _ mdecl idecl u c args (proj1 (proj1 hd)) hcR hlen)
    as [cu subsp].
  eapply (typing_subst_instance_decl Σ _ _ _ (inductive_mind p.(proj_ind))
            (InductiveDecl mdecl) u) in hPT; tea.
  2: exact (declared_projection_lookup hd).
  rw (subst_instance_projection_context_gen cu) in hPT.
  eapply (weaken_ctx Γ) in hPT; [|exact (typing_wf_local hc)].
  pose proof (subs := projection_subslet (proj1 (proj1 hd)) hcR hlen subsp).
  eapply (substitution (Δ := []) subs) in hPT. cbn in hPT.
  exists (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]). split; [|exact hPT].
  exact (type_Proj _ _ _ _ _ _ _ _ _ _ _ hd hcR hlen hF).
Qed.

Lemma proof_zip (hpp : ProofProjObligation) {Γ π} : forall {p T},
  proof_at Σ Γ p -> typing Σ Γ (zip p π) T -> proof_at Σ Γ (zip p π).
Proof using wfΣ norm hInj gaps htel.
  induction π as [|f π IH]; intros p T hp hT; [exact hp|].
  cbn in hT |- *. destruct (typing_zip_head hT) as [A hA]. destruct f as [a|pr]; cbn in hA |- *.
  - exact (IH _ _ (proof_app hp hA) hT).
  - exact (IH _ _ (hpp _ _ _ _ hp hA) hT).
Qed.

(** A sort and a product are not functions. *)
Lemma sort_not_fun {Γ s na A B} : typing Σ Γ (tSort s) (tProd na A B) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro h.
  destruct (product_type_unique h (sort_typing_canon h) whred_refl) as (na' & D' & C' & r & _).
  pose proof (whred_tSort r) as e. discriminate e.
Qed.

Lemma prod_not_fun {Γ na A B na1 D C} : typing Σ Γ (tProd na A B) (tProd na1 D C) -> False.
Proof using wfΣ norm hInj gaps htel.
  intro hp. destruct (inversion_Prod_principal hp) as (s1 & s2 & _ & _ & hps).
  destruct (product_type_unique hp hps whred_refl) as (na' & D' & C' & r & _).
  pose proof (whred_tSort r) as e. discriminate e.
Qed.

(** A term at a type whose weak-head normal form is not a product is not
    applied. *)
Lemma nonprod_not_applied {Γ t A A0 a π T} :
  typing Σ Γ t A -> whred Σ Γ A A0 -> whnf Σ Γ A0 -> (forall na D C, A0 <> tProd na D C) ->
  typing Σ Γ (zip t (fApp a :: π)) T -> False.
Proof using wfΣ norm hInj gaps htel.
  intros ht r hw hnp hT. cbn in hT. destruct (typing_zip_head hT) as [A1 hA1].
  destruct (inversion_App hA1) as (na0 & D0 & C0 & hf & _).
  destruct (product_type_unique hf ht whred_refl) as (na' & D' & C' & r' & _).
  exact (hnp _ _ _ (deep_whnf_unique_det r hw r' (dn_whnf_prod Σ Γ na' D' C'))).
Qed.

(** A term whose type is a sort or a product is not projected. *)
Lemma sortlike_not_projected {Γ t P pr π T} :
  typing Σ Γ t P -> (∑ s, P = tSort s) + (∑ na A B, P = tProd na A B) ->
  typing Σ Γ (zip t (fProj pr :: π)) T -> False.
Proof using wfΣ norm hInj gaps htel.
  intros hP hs hT. cbn in hT. destruct (typing_zip_head hT) as [A1 hA1].
  destruct (PCUICIotaTyping.inversion_Proj hA1) as (u & md & id & cd & pd & args & _ & hc & _).
  exact (not_in_inductive hc hP hs).
Qed.

(** The term that steps is not a proof. *)
Lemma rigid_not_proof {Γ T} : rigid_at Γ T -> proof_at Σ Γ T -> False.
Proof using wfΣ norm hInj gaps htel.
  intros (A & s & hA & hs & p & _ & _) (P & hp & hP).
  destruct (hAgree Γ T T P A P hp hA (cumul_Refl typing Σ Γ Conv T P hp)) as [S c].
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ S c hP s hs) as e.
  rw p in e. discriminate e.
Qed.

(** A term typed at a type that reduces to an inductive type has every other
    type reducing to a weak-head normal form that is the same inductive
    type. *)
Lemma ind_types_agree {Γ T A B i u args X} :
  typing Σ Γ T A -> typing Σ Γ T B -> whred Σ Γ A (mkApps (tInd i u) args) ->
  whred Σ Γ B X -> whnf Σ Γ X -> ∑ u' args', X = mkApps (tInd i u') args'.
Proof using wfΣ norm hInj gaps htel.
  intros hA hB r rB wB.
  destruct (hAgree Γ T T A B A hA hB (cumul_Refl typing Σ Γ Conv T A hA)) as [S c].
  destruct (conv_agree_deep hInj gaps c) as (X' & Y' & rX & wX & rY & wY & ag).
  pose proof (deep_whnf_unique_det rX wX r (dn_whnf_ind Σ Γ i u args)) as ->.
  pose proof (deep_whnf_unique_det rY wY rB wB) as ->.
  inversion ag; subst; try solve [solve_discr].
  - match goal with e : mkApps (tInd _ _) _ = mkApps (tInd i u) args |- _ =>
      pose proof e as e0; apply (f_equal head) in e0; rw !head_mkApps in e0; cbn in e0;
      injection e0 as -> end.
    now eexists _, _.
  - match goal with hne : whne _ _ (mkApps (tInd _ _) _) |- _ =>
      pose proof (deep_whne_not_whnf_former hne) as e; rw head_mkApps in e; discriminate e end.
Qed.

(** Instances of a constant related by equal normal forms of their universe
    instances are convertible. *)
Lemma normal_instance_cmp {u u'} :
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof using Type.
  revert u'. induction u as [|a u IH]; intros [|a' u'] e; cbn in e; try discriminate e.
  - constructor.
  - move/andP: e => [ea eu]. constructor; [|exact (IH _ eu)].
    apply normal_universe_eqb_spec in ea. exact ea.
Qed.

(** Two instances of a constant that is a type have sorts that are
    propositions together, when their universe instances have equal normal
    forms: both are typed in the context that extends one by the other, where
    they are convertible, so their sorts agree by Property 1. *)
Lemma const_sort_prop {Γ Δ' c u u' s s'} :
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  typing Σ Γ (tConst c u) (tSort s) -> typing Σ Δ' (tConst c u') (tSort s') ->
  Sort.is_prop s = Sort.is_prop s'.
Proof using wfΣ norm hInj gaps htel.
  intros e h h'.
  pose proof (wΔ' := typing_wf_local h').
  pose proof (h1 := weaken_ctx Δ' wΔ' h).
  pose proof (wΘ := typing_wf_local h1).
  pose proof (h2 := weakening_typing (Γ := Δ') (Γ' := []) (Γ'' := Γ) wΘ h'). cbn in h2.
  change (Σ ;;; Δ' ,,, Γ |- tConst c u' : tSort s') in h2.
  destruct (inversion_Const_consistent h1) as (decl & hd & cu).
  destruct (inversion_Const_consistent h2) as (decl' & hd' & cu').
  pose proof (declared_constant_uniq hd hd') as <-.
  pose proof (hc := cumul_Const typing Σ _ Conv c decl u u' wΘ hd cu cu' (normal_instance_cmp e)).
  destruct (hAgree _ _ _ _ _ _ h1 h2 hc) as [S cs].
  destruct (conv_agree_deep hInj gaps cs) as (X' & Y' & rX & wX & rY & wY & ag).
  pose proof (whred_tSort rX) as ->. pose proof (whred_tSort rY) as ->.
  inversion ag; subst.
  2:{ exfalso. solve_discr. }
  - match goal with H : compare_sort _ _ _ _ |- _ =>
      destruct s, s'; cbn in H |- *; try reflexivity; contradiction end.
  - exfalso. match goal with H : whne _ _ (tSort s) |- _ => exact (deep_whne_not_sort _ _ _ H) end.
Qed.

Lemma well_subst_nil {Δ σ} : wf_local Σ Δ -> Σ ;;; Δ ⊢ σ : [].
Proof using Type. intros _. split; intros x decl hn; rw nth_error_nil in hn; discriminate hn. Qed.

(** Two instances of the declared type of a constant, at universe instances
    with equal normal forms, are related closures: both are closed and typed
    in the empty context, and equal up to universes, so their normal forms
    are equal. *)
Lemma const_type_clos {Δ Δ' c decl u u'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  clos_rel Σ Δ Δ' (decl.(cst_type)@[u]) (decl.(cst_type)@[u']).
Proof using wfΣ norm.
  intros w w' hd cu cu' e.
  destruct (declared_constant_type_typing (Γ := []) localenv_nil hd cu) as [s hs].
  destruct (declared_constant_type_typing (Γ := []) localenv_nil hd cu') as [s' hs'].
  destruct (deep_type_normalization_in [] _ _ hs) as [n h].
  destruct (deep_type_normalization_in [] _ _ hs') as [n' h'].
  destruct (deep_type_ueq (uctx_refl _ []) (ueq_subst_instance _ _ (normal_instance_cmp e)) h h') as [en _].
  pose proof (cr_clos Σ Δ Δ' [] [] _ _ ids ids eq_refl (nfr_type Σ _ _ _ _ _ _ _ _ h h' en)
    (well_subst_nil w) (well_subst_nil w') (clos_sub_ids Σ Δ Δ')) as hc.
  now rw !subst_ids in hc.
Qed.

(** Two instances of a constant, at universe instances with equal normal
    forms, are related closures: the same argument, for the constants
    themselves, or both are proofs. *)
Lemma const_clos {Δ Δ' c decl u u'} :
  wf_local Σ Δ -> wf_local Σ Δ' -> declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  clos_rel Σ Δ Δ' (tConst c u) (tConst c u').
Proof using wfΣ norm.
  intros w w' hd cu cu' e.
  destruct (declared_constant_type_typing (Γ := []) localenv_nil hd cu) as [s hs].
  destruct (declared_constant_type_typing (Γ := []) localenv_nil hd cu') as [s' hs'].
  pose proof (hc := type_Const _ _ _ _ _ localenv_nil hd cu).
  pose proof (hc' := type_Const _ _ _ _ _ localenv_nil hd cu').
  pose proof (hcmp := normal_instance_cmp e).
  destruct (deep_normalization_in [] _ _ _ hc hs) as (nA & n & D).
  destruct (deep_normalization_in [] _ _ _ hc' hs') as (nA' & n' & D').
  assert (hct : ueq (global_ext_constraints Σ) (tConst c u) (tConst c u')) by (constructor; exact hcmp).
  destruct (deep_normal_ueq (uctx_refl _ []) hct (ueq_subst_instance _ _ hcmp) D D') as (en & eA & es).
  destruct (Sort.is_prop s) eqn:p.
  - apply cr_proof.
    + destruct s; try discriminate p.
      exists (decl.(cst_type)@[u]). split; [exact (type_Const _ _ _ _ _ w hd cu)|].
      exact (weaken_ctx Δ w hs).
    + destruct s; try discriminate p. pose proof (normal_sort_eqb_prop_l es) as ->.
      exists (decl.(cst_type)@[u']). split; [exact (type_Const _ _ _ _ _ w' hd cu')|].
      exact (weaken_ctx Δ' w' hs').
  - assert (p' : Sort.is_prop s' = false).
    { destruct (Sort.is_prop s') eqn:q; [|reflexivity]. destruct s'; try discriminate q.
      pose proof (normal_sort_eqb_prop_r es) as ->. discriminate p. }
    pose proof (cr_clos Σ Δ Δ' [] [] _ _ ids ids eq_refl
      (nfr_term Σ _ _ _ _ _ _ _ _ _ _ _ _ p p' D D' en eA)
      (well_subst_nil w) (well_subst_nil w') (clos_sub_ids Σ Δ Δ')) as h.
    exact h.
Qed.

End SimTyping.

(** The entries of the normal form of a spine. *)
Fixpoint nf_nth (ns : normal_form) (j : nat) : option normal_form :=
  match ns, j with
  | nfCons x _, 0 => Some x
  | nfCons _ ns, S j => nf_nth ns j
  | _, _ => None
  end.

Fixpoint nf_len (ns : normal_form) : nat :=
  match ns with nfCons _ ns => S (nf_len ns) | _ => 0 end.

Section Record.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma nf_nth_eqb {ns ns'} j x : normal_form_eqb Σ ns ns' = true -> nf_nth ns j = Some x ->
  ∑ x', (nf_nth ns' j = Some x') × (normal_form_eqb Σ x x' = true).
Proof using Type.
  revert ns ns'. induction j as [|j IH]; intros ns ns' e h;
    destruct ns; try discriminate h; destruct ns'; try discriminate e;
    cbn in e, h; move/andP: e => [e1 e2].
  - noconf h. now exists ns'1.
  - exact (IH _ _ e2 h).
Qed.

Lemma nf_len_eqb {ns ns'} : normal_form_eqb Σ ns ns' = true -> nf_len ns = nf_len ns'.
Proof using Type.
  revert ns'. induction ns; intros ns' e; destruct ns'; try discriminate e; try reflexivity.
  cbn in e |- *. move/andP: e => [_ e2]. now rw (IHns2 _ e2).
Qed.

Lemma spine_len {j} (h : normal_derivation Σ j) :
  forall Γ T l ns U, j = nj_spine Γ T l ns U -> nf_len ns = #|l|.
Proof using Type.
  induction h; intros; try discriminate.
  all: match goal with e : _ = nj_spine _ _ _ _ _ |- _ => noconf e end.
  - reflexivity.
  - cbn. f_equal. eapply IHh3; reflexivity.
  - eapply IHh; reflexivity.
  - eapply IHh2; reflexivity.
Qed.

Lemma spine_nth {j} (h : normal_derivation Σ j) :
  forall Γ T l ns U, j = nj_spine Γ T l ns U -> forall k a, nth_error l k = Some a ->
  ∑ r nA nB n A s, (nf_nth ns k = Some (nfArg r nA nB n)) × deep_normal Σ Γ a n A nA s.
Proof using Type.
  induction h; intros Γ0 T0 l0 ns0 U0 ej; try discriminate ej.
  all: noconf ej; intros zk za ea.
  - destruct zk; discriminate ea.
  - destruct zk as [|zk]; cbn in ea |- *.
    + noconf ea. eexists _, _, _, _, _, _. split; [reflexivity|eassumption].
    + eapply IHh3; [reflexivity|exact ea].
  - eapply IHh; [reflexivity|exact ea].
  - eapply IHh2; [reflexivity|exact ea].
Qed.

Lemma neutral_nf_not_construct {j} (h : normal_derivation Σ j) :
  forall Γ t i k u a A s, j = nj_neutral Γ t (nfConstruct i k u a) A s -> False.
Proof using Type.
  induction h; intros; try discriminate.
  match goal with e : _ = nj_neutral _ _ _ _ _ |- _ => noconf e end. eauto.
Qed.

(** A weak-head normal relevant term at a record type, or with the normal
    form of a record, is normalized by record eta: its normal form is the
    one of the spine of the parameters followed by its projections. *)
Lemma normal_whnf_record {Γ v n A0 nA s i mdecl idecl} :
  normal_derivation Σ (nj_normal_whnf Γ v n A0 nA s) ->
  declared_inductive Σ i mdecl idecl -> (idecl.(ind_projs) = [] -> False) ->
  (∑ u args, A0 = mkApps (tInd i u) args) + (∑ nu ns, n = nfConstruct i 0 nu ns) ->
  ∑ u args ns T, (A0 = mkApps (tInd i u) args) × (n = nfConstruct i 0 (normal_instance u) ns) ×
    normal_derivation Σ (nj_spine Γ T
      (args ++ mapi (fun k _ => tProj (mkProjection i mdecl.(ind_npars) k) v) idecl.(ind_projs))
      ns (mkApps (tInd i u) args)).
Proof using wfΣ.
  intros h hdi hproj alt. inversion h; subst.
  1-4: exfalso; destruct alt as [(u0 & a0 & e0)|(nu & ns0 & e0)]; try discriminate e0; solve_discr.
  - exfalso. assert (ei : i0 = i).
    { destruct alt as [(u0 & a0 & e0)|(nu & ns0 & e0)].
      - apply (f_equal head) in e0. rw !head_mkApps in e0. now injection e0.
      - now injection e0. }
    subst i0. match goal with hc : declared_constructor _ (i, _) _ _ _ |- _ =>
      destruct (declared_inductive_uniq hdi (proj1 hc)) as [_ <-] end. auto.
  - assert (ei : proj_ind p = i).
    { destruct alt as [(u0 & a0 & e0)|(nu & ns0 & e0)].
      - apply (f_equal head) in e0. rw !head_mkApps in e0. now injection e0.
      - now injection e0. }
    match goal with hp : declared_projection _ p _ _ _ _ |- _ =>
      destruct (declared_inductive_uniq hdi
        (eq_rect _ (fun i0 => declared_inductive Σ i0 _ _) (proj1 (proj1 hp)) _ ei)) as [<- <-] end.
    rw ei. eexists _, _, _, _. split; [reflexivity|split; [reflexivity|]]. rw -ei. eassumption.
  - exfalso. destruct alt as [(u0 & a0 & e0)|(nu & ns0 & e0)]; [|discriminate e0].
    apply (f_equal head) in e0. rw !head_mkApps in e0. injection e0 as ->.
    match goal with hd : declared_inductive _ i _ _, hp : ind_projs _ = [] |- _ =>
      destruct (declared_inductive_uniq hdi hd) as [_ <-] end. auto.
  - exfalso. destruct alt as [(u0 & a0 & e0)|(nu & ns0 & e0)].
    + match goal with hr : forall i u args mdecl idecl, A0 = _ -> _ -> _ |- _ =>
        exact (hproj (hr _ _ _ _ _ e0 hdi)) end.
    + subst n. match goal with H : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        exact (neutral_nf_not_construct H _ _ _ _ _ _ _ _ eq_refl) end.
Qed.

(** The two phases of a relevant term derivation. *)
Lemma deep_normal_whnf_inv {Γ t n G nG s} :
  Sort.is_prop s = false -> deep_normal Σ Γ t n G nG s ->
  ∑ v A0, whred Σ Γ t v × whnf Σ Γ v × whred Σ Γ G A0 × whnf Σ Γ A0 ×
    normal_derivation Σ (nj_normal_whnf Γ v n A0 nG s).
Proof using Type.
  intros p h. unfold deep_normal in h. inversion h; subst; [discriminate p|].
  match goal with H : normal_derivation _ (nj_red_term _ _ _ _ _) |- _ => inversion H; subst end.
  match goal with H : normal_derivation _ (nj_red_type _ _ _ _) |- _ => inversion H; subst end.
  eexists _, _. repeat (split; [eassumption|]). eassumption.
Qed.

(** Record eta at the level of sources: two relevant terms with equal normal
    forms at a record type have projections with equal normal forms, the
    right one after reducing the right term to its weak-head normal form. *)
Lemma record_fields {Ξ Ξ' s s' n n' G G' nG nG' srt srt' pr mdecl idecl cdecl pdecl u args} :
  whnf Σ Ξ s -> Sort.is_prop srt = false -> Sort.is_prop srt' = false ->
  deep_normal Σ Ξ s n G nG srt -> deep_normal Σ Ξ' s' n' G' nG' srt' ->
  normal_form_eqb Σ n n' = true ->
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  whred Σ Ξ G (mkApps (tInd pr.(proj_ind) u) args) ->
  ∑ v' nk nk' Ak Ak' nAk nAk' sk sk',
    whred Σ Ξ' s' v' ×
    deep_normal Σ Ξ (tProj pr s) nk Ak nAk sk × deep_normal Σ Ξ' (tProj pr v') nk' Ak' nAk' sk' ×
    (normal_form_eqb Σ nk nk' = true) × (normal_form_eqb Σ nAk nAk' = true).
Proof using wfΣ.
  intros ws p p' h h' e hp rG.
  pose proof hp as ([hdi _] & hnth & enp).
  assert (hproj : ind_projs idecl = [] -> False)
    by (intro e0; rw e0 in hnth; destruct (proj_arg pr); discriminate hnth).
  destruct (deep_normal_whnf_inv p h) as (v & A0 & rv & wv & rA & wA & hw).
  pose proof (deep_whnf_unique_det rv wv whred_refl ws) as ->.
  pose proof (deep_whnf_unique_det rA wA rG (dn_whnf_ind Σ _ _ _ _)) as ->.
  destruct (normal_whnf_record hw hdi hproj (inl (u; (args; eq_refl))))
    as (u1 & args1 & ns & T & eA & -> & hsp).
  destruct n'; try discriminate e. cbn [normal_form_eqb] in e.
  move/andP: e => [/andP [/andP [ei ek] _] ens]. apply eqb_eq in ei. apply eqb_eq in ek.
  cbn in hdi, hsp, h, hw, eA, ei. subst name constructor.
  destruct (deep_normal_whnf_inv p' h') as (v' & A0' & rv' & wv' & rA' & wA' & hw').
  destruct (normal_whnf_record hw' hdi hproj (inr (_; (_; eq_refl))))
    as (u2 & args2 & ns2 & T2 & eA' & en' & hsp').
  injection en' as _ ->.
  assert (ep : {| proj_ind := proj_ind pr; proj_npars := ind_npars mdecl; proj_arg := proj_arg pr |} = pr)
    by (destruct pr; cbn in enp |- *; now rw enp).
  assert (nth1 : forall (l : list term) t, nth_error (l ++ mapi (fun (k : nat) (_ : projection_body) =>
      tProj {| proj_ind := proj_ind pr; proj_npars := ind_npars mdecl; proj_arg := k |} t) (ind_projs idecl))
      (#|l| + proj_arg pr) = Some (tProj pr t)).
  { intros l t. rw nth_error_app_ge; [lia|].
    replace (#|l| + proj_arg pr - #|l|) with (proj_arg pr) by lia.
    rw nth_error_mapi hnth. cbn. now rw ep. }
  destruct (spine_nth hsp _ _ _ _ _ eq_refl _ _ (nth1 args1 s)) as (r & nA & nB & nk & Ak & sk & e1 & hb).
  pose proof (spine_len hsp _ _ _ _ _ eq_refl) as l1. pose proof (spine_len hsp' _ _ _ _ _ eq_refl) as l2.
  pose proof (nf_len_eqb ens) as l3. rw !length_app !mapi_length in l1 l2.
  assert (ea : #|args1| = #|args2|) by lia.
  destruct (nf_nth_eqb _ _ ens e1) as (x' & e2 & ex).
  destruct (spine_nth hsp' _ _ _ _ _ eq_refl _ _ (nth1 args2 v'))
    as (r' & nA' & nB' & nk' & Ak' & sk' & e3 & hb').
  rw -ea e2 in e3. injection e3 as ->. cbn [normal_form_eqb] in ex.
  move/andP: ex => [/andP [/andP [_ eA1] _] ek].
  exists v', nk, nk', Ak, Ak', nA, nA', sk, sk'. repeat split; assumption.
Qed.


End Record.
