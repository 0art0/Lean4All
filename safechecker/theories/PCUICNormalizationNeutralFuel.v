(* Distributed under the terms of the MIT license. *)
(** * Computational certificates for neutral evaluation *)
From MetaRocq.Utils Require Import utils.
From Equations.Prop Require Import DepElim.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationCompleteness PCUICNormalizationFuel PCUICNormalizationHeadFuel
  PCUICNormalizationTypeFuel PCUICNormalizationTermFuel PCUICNormalizationHeadProperties
  PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NeutralFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** A runtime cache exposes its inferred type at weak-head form. When a
    reference certificate already has a weak-head inferred type, the two
    types coincide by computational determinism. *)
Lemma computed_neutral_type_endpoint Γ t n A s
    (reference : deep_neutral Σ Γ t n A s)
    (normal : whnf Σ Γ A) (head : computed_neutral (Σ := Σ) Γ t) :
  head.(neutral_type) = A.
Proof.
  destruct (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ reference
    head.(neutral_form) head.(neutral_type) head.(neutral_sort) head.(neutral_derivation)).2
    as [join [left right]].
  assert (leftEndpoint : join = A).
  { exact (whred_from_whnf wfΣ Γ A join normal left). }
  assert (rightEndpoint : join = head.(neutral_type)).
  { exact (whred_from_whnf wfΣ Γ _ join
      (computed_type_head_whnf _ head.(neutral_type_derivation)) right). }
  congruence.
Qed.

(** The application certificate records every comparison the worker checks.
    Determinism transfers these comparisons to its computed caches. *)
Lemma computational_application_cache_constraints Γ na sa sb A B f nf Tf S nTf nA nB
    (function : deep_neutral Σ Γ f nf Tf S)
    (functionType : deep_type Σ Γ Tf nTf S)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    mA (computedDomain : deep_type Σ Γ A mA sa)
    mB (computedCodomain : deep_type Σ (Γ ,, vass na sa A) B mB sb)
    (head : computed_neutral (Σ := Σ) Γ f) :
  (match Tf with tProd _ _ _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  ({na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
    head.(neutral_type) = tProd na' sa' sb' A' B'}}}}}) *
  ((normal_sort_eqb Σ head.(neutral_sort) (Sort.sort_of_product sa sb) = true) *
   (normal_form_eqb Σ head.(neutral_type_form)
      (nfProd na.(binder_relevance) sa sb mA mB) = true)).
Proof.
  intros product sorts forms.
  assert (normal : whnf Σ Γ Tf).
  { destruct Tf; try contradiction. apply dn_whnf_prod. }
  pose proof (computed_neutral_type_endpoint Γ f nf Tf S function normal head) as endpoint.
  destruct head as [mf T U mT neutral typeNormal]. cbn in endpoint |- *.
  subst T.
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ functionType
    (lift_computed_type Γ Tf mT U typeNormal)) as [incomingEq incomingSort].
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ domain computedDomain)
    as [domainEq domainSort].
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ codomain computedCodomain)
    as [codomainEq codomainSort].
  split.
  - destruct Tf; try contradiction. do 5 eexists. reflexivity.
  - split.
    + eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact incomingSort|exact sorts].
    + eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact incomingEq|].
      eapply normal_form_eqb_trans; [exact forms|].
      cbn [normal_form_eqb].
      rw eqb_refl !normal_sort_eqb_refl domainEq codomainEq. reflexivity.
Qed.

Lemma normalize_application_neutral_computational_success
    (worker : normalization_worker (Σ := Σ)) Γ na sa sb A B f a
    (original : whne Σ Γ (tApp na sa sb A B f a))
    nf na' sa' sb' A' B' S nTf nA nB
    (function : deep_neutral Σ Γ f nf (tProd na' sa' sb' A' B') S)
    (functionType : deep_type Σ Γ (tProd na' sa' sb' A' B') nTf S)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (head : computed_neutral (Σ := Σ) Γ f)
    mA (hA : deep_type Σ Γ A mA sa)
    mB (hB : deep_type Σ (Γ ,, vass na sa A) B mB sb)
    narg (harg : deep_normal Σ Γ a narg A mA sa)
    mA' (hA' : deep_type Σ Γ A' mA' sa')
    narg' (harg' : deep_normal Σ Γ a narg' A' mA' sa')
    nresult (hresult : deep_type Σ Γ (subst0 [a] B') nresult sb') :
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  original_neutral worker Γ (tApp na sa sb A B f a) = Some original ->
  worker (task_neutral Γ f (Sort.sort_of_product sa sb)) = Some head ->
  worker (task_type Γ A sa) = Some (existT _ mA hA) ->
  worker (task_type (Γ ,, vass na sa A) B sb) = Some (existT _ mB hB) ->
  worker (task_term Γ a A mA sa hA) = Some (existT _ narg harg) ->
  worker (task_type Γ A' sa') = Some (existT _ mA' hA') ->
  worker (task_term Γ a A' mA' sa' hA') = Some (existT _ narg' harg') ->
  worker (task_type Γ (subst0 [a] B') sb') = Some (existT _ nresult hresult) ->
  normalize_application_neutral worker Γ na sa sb A B f a <> None.
Proof.
  intros notfix relevance sorts forms source headSuccess domainSuccess
    codomainSuccess argumentSuccess domainSuccess' argumentSuccess' resultSuccess.
  pose proof (computed_neutral_type_endpoint Γ f nf _ S function
    (dn_whnf_prod _ _ _ _ _ _ _) head) as endpoint.
  destruct (computational_application_cache_constraints Γ na sa sb A B f nf _ S nTf nA nB
    function functionType domain codomain mA hA mB hB head I sorts forms)
    as [_ [computedSorts computedForms]].
  destruct head as [mf T U mT neutral typeNormal]. cbn in endpoint, computedSorts, computedForms.
  subst T.
  eapply normalize_application_neutral_success;
    [exact source|exact notfix|exact relevance|exact headSuccess|
     exact computedSorts|exact domainSuccess|exact codomainSuccess|exact computedForms|
     exact argumentSuccess|exact domainSuccess'|exact argumentSuccess'|exact resultSuccess].
Qed.
(** Inferred types may still contain reductions in the reference certificate.
    Their weak-head representatives coincide with the runtime cache, so their
    normal forms and sorts compare without a declarative typing argument. *)
Lemma computational_neutral_cache_agreement Γ t n A s nA
    (reference : deep_neutral Σ Γ t n A s)
    (typeReference : deep_type Σ Γ A nA s)
    (head : computed_neutral (Σ := Σ) Γ t) :
  (normal_form_eqb Σ nA head.(neutral_type_form) = true) *
  (normal_sort_eqb Σ s head.(neutral_sort) = true).
Proof.
  destruct (type_head Γ A nA s typeReference) as [A' [red normal]].
  destruct (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ reference
    head.(neutral_form) head.(neutral_type) head.(neutral_sort) head.(neutral_derivation)).2
    as [join [left right]].
  assert (joinEndpoint : join = head.(neutral_type)).
  { exact (whred_from_whnf wfΣ Γ _ join
      (computed_type_head_whnf _ head.(neutral_type_derivation)) right). }
  subst join.
  pose (runtimeRed := dn_red_type Σ Γ A head.(neutral_type) s left
    (computed_type_head_whnf _ head.(neutral_type_derivation))).
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ red
    head.(neutral_type) s runtimeRed) as endpoint.
  rw endpoint in normal.
  exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (lift_computed_type Γ _ nA s normal)
    (lift_computed_type Γ _ _ _ head.(neutral_type_derivation))).
Qed.

Lemma normalize_term_neutral_computational_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s)
    n T S nT (reference : deep_neutral Σ Γ t n T S)
    (typeReference : deep_type Σ Γ T nT S)
    (head : computed_neutral (Σ := Σ) Γ t) :
  normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some head ->
  normalize_term_neutral (sq wfΣ) worker Γ t A nA s hA <> None.
Proof.
  intros sorts forms nonproduct nonrecord success.
  pose proof (non_eta_type_complete wfΣ Γ A nA s hA nonproduct nonrecord) as noneta.
  destruct (computational_neutral_cache_agreement Γ t n T S nT reference typeReference head)
    as [cacheForms cacheSorts].
  assert (computedSorts : normal_sort_eqb Σ s head.(neutral_sort) = true).
  { eapply normal_sort_eqb_trans; [exact sorts|exact cacheSorts]. }
  assert (computedForms : normal_form_eqb Σ nA head.(neutral_type_form) = true).
  { eapply normal_form_eqb_trans; [exact forms|exact cacheForms]. }
  destruct head as [nf Tf sr nTf hf hTf]. cbn in computedSorts, computedForms.
  unfold normalize_term_neutral.
  destruct (non_eta_type (sq wfΣ) A) as [[nonprod nonrec]|]; [|contradiction].
  rw success.
  apply verified_not_none; [exact computedSorts|intro sortWitness].
  apply verified_not_none; [exact computedForms|intro typeWitness]. discriminate.
Qed.

(** Projection and case annotations can request the stored inductive at a
    different representative of its sort. Type determinism transfers both
    its sort and its form to that computed request. *)
Lemma computational_inductive_cache_constraints Γ c I nI sr nc Tc src nTc
    (storedType : deep_type Σ Γ I nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src)
    mI requested (computedType : deep_type Σ Γ I mI requested)
    (head : computed_neutral (Σ := Σ) Γ c) :
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  ({i : inductive & {u : Instance.t & {args : list term &
    head.(neutral_type) = tInd i u args}}}) *
  ((normal_sort_eqb Σ head.(neutral_sort) requested = true) *
   (normal_form_eqb Σ mI head.(neutral_type_form) = true)).
Proof.
  intros inductive sorts forms.
  assert (normal : whnf Σ Γ Tc).
  { destruct Tc; try contradiction. apply dn_whnf_ind. }
  pose proof (computed_neutral_type_endpoint Γ c nc Tc src reference normal head) as endpoint.
  destruct (computational_neutral_cache_agreement Γ c nc Tc src nTc
    reference referenceType head) as [cacheForms cacheSorts].
  destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ storedType computedType)
    as [storedForms storedSorts].
  split.
  - destruct Tc; try contradiction. do 3 eexists. exact endpoint.
  - split.
    + eapply normal_sort_eqb_trans; [apply normal_sort_eqb_sym; exact cacheSorts|].
      eapply normal_sort_eqb_trans; [exact sorts|exact storedSorts].
    + eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact storedForms|].
      eapply normal_form_eqb_trans; [exact forms|exact cacheForms].
Qed.

Lemma normalize_projection_neutral_success (worker : normalization_worker (Σ := Σ))
    Γ p u params s c md id cd pd
    (original : whne Σ Γ (tProj p u params s c))
    nI (hI : deep_type Σ Γ (tInd p.(proj_ind) u params) nI id.(ind_sort)@[u])
    nparams (hparams : deep_args Σ Γ params
      (List.rev (subst_instance u (md.(ind_params) : context))) nparams)
    (head : computed_neutral (Σ := Σ) Γ c)
    nfield (hfield : deep_type Σ Γ
      (subst0 (c :: List.rev params) pd.(proj_type)@[u]) nfield s) :
  declared_projection Σ p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u -> #|params| = md.(ind_npars) ->
  forall u' args, head.(neutral_type) = tInd p.(proj_ind) u' args ->
  normal_sort_eqb Σ head.(neutral_sort) id.(ind_sort)@[u] = true ->
  normal_form_eqb Σ nI head.(neutral_type_form) = true ->
  compare_sort Σ Conv pd.(proj_sort)@[u] s ->
  #|args| = md.(ind_npars) ->
  original_neutral worker Γ (tProj p u params s c) = Some original ->
  worker (task_type Γ (tInd p.(proj_ind) u params) id.(ind_sort)@[u]) = Some (existT _ nI hI) ->
  worker (task_args Γ params (List.rev (subst_instance u md.(ind_params)))) = Some (existT _ nparams hparams) ->
  worker (task_neutral Γ c id.(ind_sort)@[u]) = Some head ->
  worker (task_type Γ (subst0 (c :: List.rev params) pd.(proj_type)@[u]) s) = Some (existT _ nfield hfield) ->
  worker (task_type Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u']) s) <> None ->
  normalize_projection_neutral worker Γ p u params s c <> None.
Proof.
  intros declared instance length u' args shape sorts forms fieldSort count source
    stored parameters scrutinee field read.
  assert (lookup : lookup_projection Σ p = Some (md, id, cd, pd)).
  { apply declared_projection_lookup_gen.
    exact (declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  assert (npars : md.(ind_npars) = p.(proj_npars)) by exact (proj2 (proj2 declared)).
  unfold normalize_projection_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_projection Σ p) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (md, id, cd, pd));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta.
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)); [|contradiction].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|contradiction].
  destruct (Nat.eq_dec #|params| md.(ind_npars)); [|contradiction].
  rw source stored parameters scrutinee.
  destruct head as [nf T sr nT neutral typeNormal]. cbn in shape, sorts, forms.
  subst T. cbn beta iota zeta.
  apply verified_not_none; [exact sorts|intro sortWitness].
  apply verified_not_none; [exact forms|intro typeWitness].
  rw field.
  apply verified_not_none; [now apply normal_sort_eqb_spec|intro fieldWitness].
  apply verified_not_none; [apply eqb_refl|intro familyWitness].
  destruct (Nat.eq_dec #|args| md.(ind_npars)); [|contradiction].
  destruct (worker (task_type Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u']) s))
    as [[nread hread]|]; [discriminate|contradiction].
Qed.

Lemma normalize_case_components_success (worker : normalization_worker (Σ := Σ))
    Γ ci md id p brs :
  worker (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))) <> None ->
  worker (task_context Γ (case_predicate_context ci.(ci_ind) md id p)) <> None ->
  worker (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort)) <> None ->
  worker (task_branches Γ ci md id p 0 id.(ind_ctors) brs) <> None ->
  normalize_case_components worker Γ ci md id p brs <> None.
Proof.
  intros arguments context returnType branches.
  unfold normalize_case_components.
  destruct (worker (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))) as [[nargs hargs]|]; [|contradiction].
  destruct (worker (task_context Γ (case_predicate_context ci.(ci_ind) md id p)))
    as [[nctx hctx]|]; [|contradiction].
  destruct (worker (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort))) as [[nret hret]|]; [|contradiction].
  destruct (worker (task_branches Γ ci md id p 0 id.(ind_ctors) brs))
    as [[nbs hbs]|]; [discriminate|contradiction].
Qed.

Lemma normalize_case_neutral_relevant_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c brs md id nI sr nc Tc src nTc
    (original : whne Σ Γ (tCase ci p c brs))
    (storedType : deep_type Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  normal_case_constraints Σ ci p p.(psort) md id ->
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  original_neutral worker Γ (tCase ci p c brs) = Some original ->
  normalize_case_components worker Γ ci md id p brs <> None ->
  normalize_type_head worker Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) id.(ind_sort)@[p.(puinst)] <> None ->
  worker (task_neutral Γ c id.(ind_sort)@[p.(puinst)]) <> None ->
  worker (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)) <> None ->
  normalize_case_neutral worker Γ ci p c brs <> None.
Proof.
  intros declared relevance constraints inductive sorts forms source components stored scrutinee result.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  destruct (checked_case_constraints_complete ci p md id constraints) as [checked checkSuccess].
  unfold normalize_case_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (md, id));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta. rw checkSuccess.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (ind_relevance id) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Relevant);
      [exact relevance|intro evidenceRel]
    end
  end.
  cbn beta iota zeta. rw source.
  destruct (normalize_case_components worker Γ ci md id p brs) as [data|]; [|contradiction].
  destruct (normalize_type_head worker Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) id.(ind_sort)@[p.(puinst)])
    as [[mI hI]|]; [|contradiction].
  destruct (worker (task_neutral Γ c id.(ind_sort)@[p.(puinst)])) as [head|]; [|contradiction].
  destruct (computational_inductive_cache_constraints Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr nc Tc src nTc
    storedType reference referenceType mI id.(ind_sort)@[p.(puinst)]
    (lift_computed_type Γ _ mI _ hI) head inductive sorts forms)
    as [[i [u [args shape]]] [cacheSorts cacheForms]].
  destruct head as [nf T S nT neutral typeNormal]. cbn in shape, cacheSorts, cacheForms.
  subst T. cbn beta iota zeta.
  apply verified_not_none; [exact cacheSorts|intro sortWitness].
  apply verified_not_none; [exact cacheForms|intro typeWitness].
  unfold finish_neutral.
  destruct (worker (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)))
    as [[nresult hresult]|]; [discriminate|contradiction].
Qed.

Lemma normalize_case_neutral_empty_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c md id nI
    (hI : deep_type Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp)
    nc (hc : deep_normal Σ Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_ctors) = [] ->
  id.(ind_relevance) = Irrelevant -> normal_case_constraints Σ ci p p.(psort) md id ->
  normalize_case_components worker Γ ci md id p [] <> None ->
  worker (task_type Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) sSProp) = Some (existT _ nI hI) ->
  worker (task_term Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp hI) = Some (existT _ nc hc) ->
  worker (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)) <> None ->
  normalize_case_neutral worker Γ ci p c [] <> None.
Proof.
  intros declared constructors relevance constraints components stored scrutinee result.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (md, id)).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  destruct (checked_case_constraints_complete ci p md id constraints) as [checked checkSuccess].
  unfold normalize_case_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (md, id));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta. rw checkSuccess.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (ind_relevance id) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Irrelevant);
      [exact relevance|intro evidenceRel]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (ind_ctors id) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := []);
      [exact constructors|intro evidenceCtors]
    end
  end.
  cbn beta iota zeta.
  destruct (normalize_case_components worker Γ ci md id p []) as [data|]; [|contradiction].
  rw stored scrutinee. unfold finish_neutral.
  destruct (worker (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)))
    as [[nresult hresult]|]; [discriminate|contradiction].
Qed.

Lemma normalize_irrelevant_case_neutral_success
    (worker : normalization_worker (Σ := Σ)) Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : deep_type Σ (ic_context data) (ic_left data) nl p.(psort))
    (right : deep_type Σ (ic_context data) (ic_right data) nr p.(psort))
    ml mr (hleft : deep_type Σ (ic_context data) (ic_left data) ml p.(psort))
    (hright : deep_type Σ (ic_context data) (ic_right data) mr p.(psort)) nI
    (hI : deep_type Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp)
    nc (hc : deep_normal Σ Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) :
  normal_case_guard Σ (ic_cdecl data) nl nr = false ->
  worker (task_type (ic_context data) (ic_left data) p.(psort)) = Some (existT _ ml hleft) ->
  worker (task_type (ic_context data) (ic_right data) p.(psort)) = Some (existT _ mr hright) ->
  normalize_case_components worker Γ ci data.(ic_mdecl) data.(ic_idecl) p brs <> None ->
  worker (task_type Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) sSProp) = Some (existT _ nI hI) ->
  worker (task_term Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp hI) = Some (existT _ nc hc) ->
  worker (task_type Γ
    (case_result_type ci data.(ic_mdecl) data.(ic_idecl) p p.(pindices) c) p.(psort)) <> None ->
  normalize_irrelevant_case_neutral worker Γ ci p c brs data <> None.
Proof.
  intros different leftSuccess rightSuccess components stored scrutinee result.
  assert (comparison : normal_case_guard Σ (ic_cdecl data) ml mr = false).
  { unfold normal_case_guard in *.
    rw -(normal_form_eqb_compat Σ nl ml nr mr
      (PCUICDeepNormalDeterminism.deep_type_unique wfΣ left hleft).1
      (PCUICDeepNormalDeterminism.deep_type_unique wfΣ right hright).1).
    exact different. }
  unfold normalize_irrelevant_case_neutral. rw leftSuccess rightSuccess.
  apply verified_not_none; [rw comparison; reflexivity|intro differentWitness].
  destruct (normalize_case_components worker Γ ci data.(ic_mdecl) data.(ic_idecl) p brs)
    as [computed|]; [|contradiction].
  rw stored scrutinee. unfold finish_neutral.
  destruct (worker (task_type Γ
    (case_result_type ci data.(ic_mdecl) data.(ic_idecl) p p.(pindices) c) p.(psort)))
    as [[nresult hresult]|]; [discriminate|contradiction].
Qed.

Lemma normalize_case_neutral_irrelevant_success (worker : normalization_worker (Σ := Σ))
    Γ ci p c brs (data : irrelevant_case_data Σ Γ ci p c brs) :
  (forall actual, normalize_irrelevant_case_neutral worker Γ ci p c brs actual <> None) ->
  normalize_case_neutral worker Γ ci p c brs <> None.
Proof.
  intro complete.
  assert (lookup : lookup_inductive Σ ci.(ci_ind) = Some (data.(ic_mdecl), data.(ic_idecl))).
  { apply declared_inductive_lookup_gen.
    exact (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) data.(ic_declared)). }
  destruct (checked_case_constraints_complete ci p data.(ic_mdecl) data.(ic_idecl)
    data.(ic_constraints)) as [constraints present].
  unfold normalize_case_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_inductive Σ ci.(ci_ind)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some (data.(ic_mdecl), data.(ic_idecl)));
      [exact lookup|intro evidence]
    end
  end.
  cbn beta iota zeta. rw present.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern data.(ic_idecl).(ind_relevance) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Irrelevant);
      [exact data.(ic_relevance)|intro evidenceRel]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern data.(ic_idecl).(ind_ctors) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := [data.(ic_cdecl)]);
      [exact data.(ic_one_constructor)|intro evidenceCtors]
    end
  end.
  cbn beta iota zeta.
  lazymatch goal with |- context [checked_irrelevant_case _ _ _ _ _ _ _ ?declared ?constraints' ?irrelevant] =>
    destruct (checked_irrelevant_case_complete Γ ci p c brs data declared constraints' irrelevant)
      as [actual available]; rw available
  end.
  apply complete.
Qed.

Lemma computational_inductive_sort Γ i u args md id n s
    (reference : deep_type Σ Γ (tInd i u args) n s) :
  declared_inductive Σ i md id -> normal_sort_eqb Σ s id.(ind_sort)@[u] = true.
Proof.
  intro declared.
  destruct (type_head Γ (tInd i u args) n s reference) as [I' [red normal]].
  depelim red.
  assert (endpoint : I' = tInd i u args).
  { eapply (whred_from_whnf wfΣ); [apply dn_whnf_ind|exact red1]. }
  subst I'. depelim normal.
  - pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      as declaration.
    pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
      as referenceDeclaration.
    destruct (declared_inductive_inj declaration referenceDeclaration) as [sameMd sameId].
    subst. exact e.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ normal1) as impossible.
    discriminate impossible.
Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma normalize_term_head_neutral_computational_success
    (worker : normalization_worker (Σ := Σ)) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (normal : whnf Σ Γ t)
    n T S nT (reference : deep_neutral Σ Γ t n T S)
    (typeReference : deep_type Σ Γ T nT S)
    (result : computed_neutral (Σ := Σ) Γ t) :
  whne Σ Γ t -> normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i u args md id, A = tInd i u args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  worker (task_neutral Γ t s) = Some result ->
  normalize_term_head (sq wfΣ) guards worker Γ t A nA s hA normal <> None.
Proof.
  intros neutral sorts forms nonproduct nonrecord success.
  pose proof (PCUICDeepNormalDeterminism.whne_not_value_former Γ t neutral)
    as notvalue.
  depelim hA.
  - destruct t; try discriminate notvalue;
      cbn [normalize_term_head normalize_term_head_certificate normalize_term_sort];
      eapply normalize_term_neutral_computational_success; eauto.
  - contradiction.
  - cbn [normalize_term_head normalize_term_head_certificate normalize_term_ind].
    unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record idecl) at 1 in F in
      lazymatch abstracted with ?fn ?input =>
        eapply observed_not_none with (next := fn) (observed := false);
        [exact (nonrecord i u args mdecl idecl eq_refl d)|intro eta]
      end
    end.
    cbn.
    destruct t; try discriminate notvalue.
    all: cbn beta iota zeta.
    all: try solve [unfold normalize_term_ind_other;
      cbn [decompose_app decompose_app_rec computational_decomposition
        computational_decomposition_rec];
      eapply normalize_term_neutral_computational_success; eauto].
    all: lazymatch type of neutral with whne _ _ ?term =>
      pose proof (computational_decomposition term) as decomposition;
      destruct (decompose_app term) as [head arguments] eqn:parts;
      cbn in decomposition;
      unfold normalize_term_ind_other;
      lazymatch goal with |- ?F ?witness <> None =>
        let abstracted := eval pattern (decompose_app term) at 1 in F in
        lazymatch abstracted with ?fn ?input =>
          eapply observed_not_none with (next := fn) (observed := (head, arguments));
          [exact parts|intro same]
        end
      end
    end.
    all: cbn beta iota zeta.
    all: apply (@transport_option_not_none term
      (fun t0 => {n : normal_form & deep_normal_whnf Σ Γ t0 n
        (tInd i u args) (nfInd i (normal_instance u) nargs) s}) _ _ same).
    all: destruct head.
    all: cbn [fst snd] in decomposition |- *.
    all: try solve [lazymatch type of decomposition with
      | ?term = mkApps (tCoFix ?ds ?idx) ?args =>
        assert (impossible : whne Σ Γ (mkApps (tCoFix ds idx) args))
          by (rw -decomposition; exact neutral);
        exact (False_rect _ (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix
          Γ ds idx args impossible))
      end].
    all: rw -decomposition.
    all: eapply normalize_term_neutral_computational_success; eauto.
  - cbn [normalize_term_head normalize_term_head_certificate].
    eapply normalize_term_neutral_computational_success; eauto.
Qed.

(** The argument entry point supplies the exact domain certificate needed by
    its term query. Fuel monotonicity preserves this shared cache when all
    recursive calls are brought to one fuel. *)
Lemma computational_neutral_application_fuel Γ na sa sb A B f a hint
    nf na' sa' sb' A' B' S nTf nA nB
    (original : whne Σ Γ (tApp na sa sb A B f a))
    (function : deep_neutral Σ Γ f nf (tProd na' sa' sb' A' B') S)
    (functionType : deep_type Σ Γ (tProd na' sa' sb' A' B') nTf S)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  isFixApp f = false -> isSortRel sa na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB) = true ->
  query_fuel_bound wfΣ guards (task_head Γ (tApp na sa sb A B f a)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ f (Sort.sort_of_product sa sb)) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ a A sa <> None} ->
  query_fuel_bound wfΣ guards (task_type (Γ ,, vass na sa A) B sb) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ a A' sa' <> None} ->
  query_fuel_bound wfΣ guards (task_type Γ (subst0 [a] B') sb') ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tApp na sa sb A B f a) hint).
Proof.
  intros notfix relevance sorts forms [sourceFuel [sourceHead sourceSuccess]]
    [functionFuel [head functionSuccess]] entry [codomainFuel [[mB hB] codomainSuccess]]
    entry' [resultFuel [[nresult hresult] resultSuccess]].
  destruct (normalize_with_fuel_bound wfΣ guards Γ a A sa entry)
    as [entryFuel [mA [hA [narg [harg [domainSuccess argumentSuccess]]]]]].
  destruct (normalize_with_fuel_bound wfΣ guards Γ a A' sa' entry')
    as [entryFuel' [mA' [hA' [narg' [harg' [domainSuccess' argumentSuccess']]]]]].
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tApp na sa sb A B f a) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + functionFuel + entryFuel + codomainFuel + entryFuel' + resultFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization (sq wfΣ) guards fuel)
    Γ (tApp na sa sb A B f a) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards functionFuel fuel ltac:(unfold fuel; lia)
    _ _ functionSuccess) as functionLater.
  pose proof (run_normalization_extends wfΣ guards entryFuel fuel ltac:(unfold fuel; lia)
    _ _ domainSuccess) as domainLater.
  pose proof (run_normalization_extends wfΣ guards entryFuel fuel ltac:(unfold fuel; lia)
    _ _ argumentSuccess) as argumentLater.
  pose proof (run_normalization_extends wfΣ guards codomainFuel fuel ltac:(unfold fuel; lia)
    _ _ codomainSuccess) as codomainLater.
  pose proof (run_normalization_extends wfΣ guards entryFuel' fuel ltac:(unfold fuel; lia)
    _ _ domainSuccess') as domainLater'.
  pose proof (run_normalization_extends wfΣ guards entryFuel' fuel ltac:(unfold fuel; lia)
    _ _ argumentSuccess') as argumentLater'.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (notfixapp : isFixApp (tApp na sa sb A B f a) = false).
  { unfold isFixApp. rw (head_tapp (mk_app_annot na sa sb A B a) f). exact notfix. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tApp na sa sb A B f a) hint <> None).
  unfold normalize_neutral. rw notfixapp.
  exact (normalize_application_neutral_computational_success
    (run_normalization (sq wfΣ) guards fuel) Γ na sa sb A B f a sourceNeutral
    nf na' sa' sb' A' B' S nTf nA nB function functionType domain codomain head mA hA mB hB
    narg harg mA' hA' narg' harg' nresult hresult notfix relevance sorts forms sourceLater
    functionLater domainLater codomainLater argumentLater domainLater' argumentLater' resultLater).
Defined.
(** Projection fuel combines the recursive queries while checking the cached
    inductive type against the sort requested by the evaluator. *)
Lemma computational_neutral_projection_fuel Γ p u params s c md id cd pd hint
    nI sr nc u' args src nTc
    (original : whne Σ Γ (tProj p u params s c))
    (storedType : deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr)
    (reference : deep_neutral Σ Γ c nc (tInd p.(proj_ind) u' args) src)
    (referenceType : deep_type Σ Γ (tInd p.(proj_ind) u' args) nTc src) :
  declared_projection Σ p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u -> #|params| = md.(ind_npars) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  compare_sort Σ Conv pd.(proj_sort)@[u] s ->
  #|args| = md.(ind_npars) ->
  query_fuel_bound wfΣ guards (task_head Γ (tProj p u params s c)) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (tInd p.(proj_ind) u params) id.(ind_sort)@[u]) ->
  query_fuel_bound wfΣ guards
    (task_args Γ params (List.rev (subst_instance u md.(ind_params)))) ->
  query_fuel_bound wfΣ guards (task_neutral Γ c id.(ind_sort)@[u]) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (subst0 (c :: List.rev params) pd.(proj_type)@[u]) s) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u']) s) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tProj p u params s c) hint).
Proof.
  intros declared instance length sorts forms fieldSort count
    [sourceFuel [sourceHead sourceSuccess]] [storedFuel [[mI hI] storedSuccess]]
    [paramsFuel [[nparams hparams] paramsSuccess]]
    [scrutineeFuel [head scrutineeSuccess]] [fieldFuel [[nfield hfield] fieldSuccess]]
    [readFuel [[nread hread] readSuccess]].
  destruct (computational_inductive_cache_constraints Γ c
    (tInd p.(proj_ind) u params) nI sr nc _ src nTc storedType reference
    referenceType mI id.(ind_sort)@[u] hI head I sorts forms)
    as [_ [cacheSorts cacheForms]].
  pose proof (computed_neutral_type_endpoint Γ c nc _ src reference
    (dn_whnf_ind _ _ _ _ _) head) as shape.
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tProj p u params s c) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + storedFuel + paramsFuel + scrutineeFuel + fieldFuel + readFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization (sq wfΣ) guards fuel)
    Γ (tProj p u params s c) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards storedFuel fuel ltac:(unfold fuel; lia)
    _ _ storedSuccess) as storedLater.
  pose proof (run_normalization_extends wfΣ guards paramsFuel fuel ltac:(unfold fuel; lia)
    _ _ paramsSuccess) as paramsLater.
  pose proof (run_normalization_extends wfΣ guards scrutineeFuel fuel ltac:(unfold fuel; lia)
    _ _ scrutineeSuccess) as scrutineeLater.
  pose proof (run_normalization_extends wfΣ guards fieldFuel fuel ltac:(unfold fuel; lia)
    _ _ fieldSuccess) as fieldLater.
  pose proof (run_normalization_extends wfΣ guards readFuel fuel ltac:(unfold fuel; lia)
    _ _ readSuccess) as readLater.
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tProj p u params s c) hint <> None).
  cbn [normalize_neutral isFixApp PCUICAstUtils.head].
  exact (normalize_projection_neutral_success (run_normalization (sq wfΣ) guards fuel)
    Γ p u params s c md id cd pd sourceNeutral mI hI nparams hparams head
    nfield hfield declared instance length u' args shape cacheSorts cacheForms fieldSort count
    sourceLater storedLater paramsLater scrutineeLater fieldLater (ltac:(rw readLater; discriminate))).
Defined.

Lemma computational_neutral_relevant_case_fuel Γ ci p c brs md id hint
    nI sr nc Tc src nTc
    (original : whne Σ Γ (tCase ci p c brs))
    (storedType : deep_type Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr)
    (reference : deep_neutral Σ Γ c nc Tc src)
    (referenceType : deep_type Σ Γ Tc nTc src) :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  normal_case_constraints Σ ci p p.(psort) md id ->
  (match Tc with tInd _ _ _ => True | _ => False end) ->
  normal_sort_eqb Σ src sr = true -> normal_form_eqb Σ nI nTc = true ->
  query_fuel_bound wfΣ guards (task_head Γ (tCase ci p c brs)) ->
  query_fuel_bound wfΣ guards (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))) ->
  query_fuel_bound wfΣ guards (task_context Γ (case_predicate_context ci.(ci_ind) md id p)) ->
  query_fuel_bound wfΣ guards (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_branches Γ ci md id p 0 id.(ind_ctors) brs) ->
  type_head_fuel_bound wfΣ guards Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) id.(ind_sort)@[p.(puinst)] ->
  query_fuel_bound wfΣ guards (task_neutral Γ c id.(ind_sort)@[p.(puinst)]) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tCase ci p c brs) hint).
Proof.
  intros declared relevance constraints inductive sorts forms
    [sourceFuel [sourceHead sourceSuccess]] [argsFuel [args argsSuccess]]
    [contextFuel [context contextSuccess]] [returnFuel [returnType returnSuccess]]
    [branchesFuel [branches branchesSuccess]] [storedFuel storedSuccess]
    [scrutineeFuel [scrutinee scrutineeSuccess]] [resultFuel [result resultSuccess]].
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (tCase ci p c brs) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + argsFuel + contextFuel + returnFuel + branchesFuel +
    storedFuel + scrutineeFuel + resultFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization (sq wfΣ) guards fuel)
    Γ (tCase ci p c brs) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards argsFuel fuel ltac:(unfold fuel; lia)
    _ _ argsSuccess) as argsLater.
  pose proof (run_normalization_extends wfΣ guards contextFuel fuel ltac:(unfold fuel; lia)
    _ _ contextSuccess) as contextLater.
  pose proof (run_normalization_extends wfΣ guards returnFuel fuel ltac:(unfold fuel; lia)
    _ _ returnSuccess) as returnLater.
  pose proof (run_normalization_extends wfΣ guards branchesFuel fuel ltac:(unfold fuel; lia)
    _ _ branchesSuccess) as branchesLater.
  pose proof (type_head_fuel_extends wfΣ guards _ _ _ storedFuel fuel
    ltac:(unfold fuel; lia) storedSuccess) as storedLater.
  pose proof (run_normalization_extends wfΣ guards scrutineeFuel fuel ltac:(unfold fuel; lia)
    _ _ scrutineeSuccess) as scrutineeLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tCase ci p c brs) hint <> None).
  cbn [normalize_neutral isFixApp PCUICAstUtils.head].
  eapply (normalize_case_neutral_relevant_success
    (run_normalization (sq wfΣ) guards fuel) Γ ci p c brs md id nI sr nc Tc src nTc
    sourceNeutral storedType reference referenceType);
    [exact declared|exact relevance|exact constraints|exact inductive|exact sorts|exact forms|
      exact sourceLater| |exact storedLater| |].
  - apply normalize_case_components_success.
    + rw argsLater. discriminate.
    + rw contextLater. discriminate.
    + rw returnLater. discriminate.
    + rw branchesLater. discriminate.
  - rw scrutineeLater. discriminate.
  - rw resultLater. discriminate.
Defined.

Lemma normalize_fix_neutral_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx decl args hint nargs A
    (original : whne Σ Γ (mkApps (tFix ds idx) args))
    (reference : deep_spine Σ Γ (tFix ds idx) decl.(dtype) args nargs A) :
  nth_error ds idx = Some decl -> fix_guard Σ Γ ds -> wf_fixpoint Σ ds ->
  original_neutral worker Γ (mkApps (tFix ds idx) args) = Some original ->
  worker (task_mfix Γ (fix_context ds) ds) <> None ->
  worker (task_spine Γ (tFix ds idx) decl.(dtype) args hint) <> None ->
  worker (task_type Γ A hint) <> None ->
  normalize_fix_neutral guards worker Γ (mkApps (tFix ds idx) args) hint <> None.
Proof.
  intros selected guarded wellformed source definitions spine result.
  unfold normalize_fix_neutral.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (decompose_app (mkApps (tFix ds idx) args)) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := (tFix ds idx, args));
      [apply decompose_app_mkApps; reflexivity|intro evidence]
    end
  end.
  cbn beta iota zeta.
  apply (transport_option_not_none (fun t => computed_neutral Γ t)).
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some decl);
      [exact selected|intro evidenceSelected]
    end
  end.
  cbn beta iota zeta.
  destruct (guards Fix Γ ds); [|contradiction].
  apply verified_not_none; [exact wellformed|intro wfWitness].
  rw source.
  destruct (worker (task_mfix Γ (fix_context ds) ds)) as [[nds hds]|]; [|contradiction].
  destruct (worker (task_spine Γ (tFix ds idx) decl.(dtype) args hint))
    as [[margs [B hspine]]|]; [|contradiction].
  pose proof (computational_spine_result_type wfΣ Γ (tFix ds idx) decl.(dtype)
    args nargs A reference margs B hspine) as endpoint.
  subst B. destruct (worker (task_type Γ A hint)) as [[nA hA]|]; [discriminate|contradiction].
Qed.

Lemma computational_neutral_fix_fuel Γ ds idx decl args hint nargs A
    (original : whne Σ Γ (mkApps (tFix ds idx) args))
    (reference : deep_spine Σ Γ (tFix ds idx) decl.(dtype) args nargs A) :
  nth_error ds idx = Some decl -> fix_guard Σ Γ ds -> wf_fixpoint Σ ds ->
  query_fuel_bound wfΣ guards (task_head Γ (mkApps (tFix ds idx) args)) ->
  query_fuel_bound wfΣ guards (task_mfix Γ (fix_context ds) ds) ->
  query_fuel_bound wfΣ guards (task_spine Γ (tFix ds idx) decl.(dtype) args hint) ->
  query_fuel_bound wfΣ guards (task_type Γ A hint) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (mkApps (tFix ds idx) args) hint).
Proof.
  intros selected guarded wellformed [sourceFuel [sourceHead sourceSuccess]]
    [definitionsFuel [definitions definitionsSuccess]] [spineFuel [spine spineSuccess]]
    [resultFuel [result resultSuccess]].
  destruct (run_original_neutral_complete wfΣ guards sourceFuel Γ
    (mkApps (tFix ds idx) args) sourceHead original sourceSuccess) as [sourceNeutral sourceCache].
  pose (fuel := (sourceFuel + definitionsFuel + spineFuel + resultFuel)%nat).
  assert (sourceLater : original_neutral (run_normalization (sq wfΣ) guards fuel)
    Γ (mkApps (tFix ds idx) args) = Some sourceNeutral).
  { eapply original_neutral_extends; [|exact sourceCache].
    apply run_normalization_extends. unfold fuel. lia. }
  pose proof (run_normalization_extends wfΣ guards definitionsFuel fuel ltac:(unfold fuel; lia)
    _ _ definitionsSuccess) as definitionsLater.
  pose proof (run_normalization_extends wfΣ guards spineFuel fuel ltac:(unfold fuel; lia)
    _ _ spineSuccess) as spineLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (mkApps (tFix ds idx) args) hint <> None).
  assert (isfix : isFixApp (mkApps (tFix ds idx) args) = true).
  { unfold isFixApp, PCUICAstUtils.head. rw decompose_app_mkApps; reflexivity. }
  unfold normalize_neutral. rw isfix.
  eapply (normalize_fix_neutral_success (run_normalization (sq wfΣ) guards fuel)
    Γ ds idx decl args hint nargs A sourceNeutral reference);
    [exact selected|exact guarded|exact wellformed|exact sourceLater| | |].
  - rw definitionsLater. discriminate.
  - rw spineLater. discriminate.
  - rw resultLater. discriminate.
Defined.

(** An irrelevant scrutinee succeeds immediately once its type is computed. *)
Lemma computational_neutral_empty_case_fuel Γ ci p c md id hint :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_ctors) = [] ->
  id.(ind_relevance) = Irrelevant -> normal_case_constraints Σ ci p p.(psort) md id ->
  query_fuel_bound wfΣ guards (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))) ->
  query_fuel_bound wfΣ guards (task_context Γ (case_predicate_context ci.(ci_ind) md id p)) ->
  query_fuel_bound wfΣ guards (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_type Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) sSProp) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (case_result_type ci md id p p.(pindices) c) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tCase ci p c []) hint).
Proof.
  intros declared constructors relevance constraints
    [argsFuel [args argsSuccess]] [contextFuel [context contextSuccess]]
    [returnFuel [returnType returnSuccess]] [storedFuel [[nI hI] storedSuccess]]
    [resultFuel [result resultSuccess]].
  pose (fuel := Datatypes.S (argsFuel + contextFuel + returnFuel + storedFuel + resultFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards argsFuel fuel ltac:(unfold fuel; lia)
    _ _ argsSuccess) as argsLater.
  pose proof (run_normalization_extends wfΣ guards contextFuel fuel ltac:(unfold fuel; lia)
    _ _ contextSuccess) as contextLater.
  pose proof (run_normalization_extends wfΣ guards returnFuel fuel ltac:(unfold fuel; lia)
    _ _ returnSuccess) as returnLater.
  pose proof (run_normalization_extends wfΣ guards storedFuel fuel ltac:(unfold fuel; lia)
    _ _ storedSuccess) as storedLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tCase ci p c []) hint <> None).
  cbn [normalize_neutral isFixApp PCUICAstUtils.head].
  eapply (normalize_case_neutral_empty_success (run_normalization (sq wfΣ) guards fuel)
    Γ ci p c md id nI hI (nfProof nI) (dn_normal_proof Σ Γ c _ nI hI));
    [exact declared|exact constructors|exact relevance|exact constraints| |exact storedLater| |].
  - apply normalize_case_components_success.
    + rw argsLater. discriminate.
    + rw contextLater. discriminate.
    + rw returnLater. discriminate.
    + rw constructors. unfold fuel. discriminate.
  - unfold fuel. reflexivity.
  - rw resultLater. discriminate.
Defined.

Lemma computational_neutral_irrelevant_case_fuel Γ ci p c brs hint
    (data : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (left : deep_type Σ (ic_context data) (ic_left data) nl p.(psort))
    (right : deep_type Σ (ic_context data) (ic_right data) nr p.(psort)) :
  normal_case_guard Σ (ic_cdecl data) nl nr = false ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_left data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_type (ic_context data) (ic_right data) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope data.(ic_mdecl) data.(ic_idecl) p.(puinst)))) ->
  query_fuel_bound wfΣ guards
    (task_context Γ (case_predicate_context ci.(ci_ind) data.(ic_mdecl) data.(ic_idecl) p)) ->
  query_fuel_bound wfΣ guards
    (task_type (Γ ,,, case_predicate_context ci.(ci_ind) data.(ic_mdecl) data.(ic_idecl) p)
      p.(preturn) p.(psort)) ->
  query_fuel_bound wfΣ guards
    (task_branches Γ ci data.(ic_mdecl) data.(ic_idecl) p 0 data.(ic_idecl).(ind_ctors) brs) ->
  query_fuel_bound wfΣ guards (task_type Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) sSProp) ->
  query_fuel_bound wfΣ guards (task_type Γ
    (case_result_type ci data.(ic_mdecl) data.(ic_idecl) p p.(pindices) c) p.(psort)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tCase ci p c brs) hint).
Proof.
  intros different [leftFuel [[ml hleft] leftSuccess]] [rightFuel [[mr hright] rightSuccess]]
    [argsFuel [args argsSuccess]] [contextFuel [context contextSuccess]]
    [returnFuel [returnType returnSuccess]] [branchesFuel [branches branchesSuccess]]
    [storedFuel [[nI hI] storedSuccess]] [resultFuel [result resultSuccess]].
  pose (fuel := Datatypes.S (leftFuel + rightFuel + argsFuel + contextFuel + returnFuel +
    branchesFuel + storedFuel + resultFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards leftFuel fuel ltac:(unfold fuel; lia)
    _ _ leftSuccess) as leftLater.
  pose proof (run_normalization_extends wfΣ guards rightFuel fuel ltac:(unfold fuel; lia)
    _ _ rightSuccess) as rightLater.
  pose proof (run_normalization_extends wfΣ guards argsFuel fuel ltac:(unfold fuel; lia)
    _ _ argsSuccess) as argsLater.
  pose proof (run_normalization_extends wfΣ guards contextFuel fuel ltac:(unfold fuel; lia)
    _ _ contextSuccess) as contextLater.
  pose proof (run_normalization_extends wfΣ guards returnFuel fuel ltac:(unfold fuel; lia)
    _ _ returnSuccess) as returnLater.
  pose proof (run_normalization_extends wfΣ guards branchesFuel fuel ltac:(unfold fuel; lia)
    _ _ branchesSuccess) as branchesLater.
  pose proof (run_normalization_extends wfΣ guards storedFuel fuel ltac:(unfold fuel; lia)
    _ _ storedSuccess) as storedLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (components : normalize_case_components (run_normalization (sq wfΣ) guards fuel)
    Γ ci data.(ic_mdecl) data.(ic_idecl) p brs <> None).
  { apply normalize_case_components_success.
    - rw argsLater. discriminate.
    - rw contextLater. discriminate.
    - rw returnLater. discriminate.
    - rw branchesLater. discriminate. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tCase ci p c brs) hint <> None).
  cbn [normalize_neutral isFixApp PCUICAstUtils.head].
  apply (normalize_case_neutral_irrelevant_success _ Γ ci p c brs data). intro actual.
  destruct (PCUICDeepNormalDeterminism.ic_components_unique wfΣ data actual)
    as [[[mdEq idEq] cdEq] brEq].
  destruct (run_type_success_transport wfΣ guards fuel _ _ _ _ hleft _ _
    (PCUICDeepNormalDeterminism.ic_context_unique wfΣ data actual)
    (PCUICDeepNormalDeterminism.ic_left_unique wfΣ data actual) leftLater)
    as [hal leftActual].
  destruct (run_type_success_transport wfΣ guards fuel _ _ _ _ hright _ _
    (PCUICDeepNormalDeterminism.ic_context_unique wfΣ data actual)
    (PCUICDeepNormalDeterminism.ic_right_unique wfΣ data actual) rightLater)
    as [har rightActual].
  assert (actualLeft : deep_type Σ (ic_context actual) (ic_left actual) nl p.(psort)).
  { rw -(PCUICDeepNormalDeterminism.ic_context_unique wfΣ data actual)
      -(PCUICDeepNormalDeterminism.ic_left_unique wfΣ data actual). exact left. }
  assert (actualRight : deep_type Σ (ic_context actual) (ic_right actual) nr p.(psort)).
  { rw -(PCUICDeepNormalDeterminism.ic_context_unique wfΣ data actual)
      -(PCUICDeepNormalDeterminism.ic_right_unique wfΣ data actual). exact right. }
  eapply (normalize_irrelevant_case_neutral_success (run_normalization (sq wfΣ) guards fuel)
    Γ ci p c brs actual nl nr actualLeft actualRight ml mr hal har nI hI
    (nfProof nI) (dn_normal_proof Σ Γ c _ nI hI));
    [now rw cdEq|exact leftActual|exact rightActual| |exact storedLater| |].
  - rw mdEq idEq. exact components.
  - unfold fuel. reflexivity.
  - rw mdEq idEq resultLater. discriminate.
Defined.

Lemma computational_neutral_term_fuel Γ t u A A' nA s
    (typeRed : deep_red_type Σ Γ A A' s)
    (typeNormal : deep_type_whnf Σ Γ A' nA s)
    n T S nT (reference : deep_neutral Σ Γ u n T S)
    (typeReference : deep_type Σ Γ T nT S) :
  Sort.is_sprop s = false -> whred Σ Γ t u ->
  normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A' with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i ui args md id, A' = tInd i ui args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_neutral Γ u s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nA s (dn_type_red Σ Γ A A' nA s typeRed typeNormal)).
Proof.
  intros nonproof red sorts forms nonproduct nonrecord
    [headFuel [head headSuccess]] [neutralFuel [result neutralSuccess]].
  pose (fuel := (headFuel + neutralFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards neutralFuel fuel ltac:(unfold fuel; lia)
    _ _ neutralSuccess) as neutralLater.
  pose (neutral := PCUICDeepNormalDeterminism.normal_derivation_neutral_whne reference).
  assert (endpoint : head.(head_term) = u).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_ne; exact neutral|exact headLater]. }
  assert (succeeds : normalize_nonproof_term (sq wfΣ) guards
    (run_normalization (sq wfΣ) guards fuel) Γ t A nA s
    (dn_type_red Σ Γ A A' nA s typeRed typeNormal) nonproof <> None).
  { unfold normalize_nonproof_term. cbn [type_head normalized_type_head_certificate].
    rw headLater. destruct head as [v reduction normal cache]. cbn in endpoint |- *.
    subst v.
    pose proof (normalize_term_head_neutral_computational_success
      (run_normalization (sq wfΣ) guards fuel) Γ u A' nA s typeNormal normal
      n T S nT reference typeReference result neutral sorts forms nonproduct nonrecord neutralLater)
      as complete.
    destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
      Γ u A' nA s typeNormal normal) as [[nf cert]|]; [discriminate|contradiction]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s; [discriminate nonproof| |].
  all: assert (canonical : nonproof = eq_refl) by (apply UIP_dec; decide equality).
  all: rw canonical in succeeds; exact succeeds.
Defined.
(** The entry point compares its computed type cache with the reference
    form before passing the exact cache certificate to the term task. *)
Lemma computational_neutral_entry_fuel Γ t u A A' nA s
    (typeRed : deep_red_type Σ Γ A A' s)
    (typeNormal : deep_type_whnf Σ Γ A' nA s)
    n T S nT (reference : deep_neutral Σ Γ u n T S)
    (typeReference : deep_type Σ Γ T nT S) :
  Sort.is_sprop s = false -> whred Σ Γ t u ->
  normal_sort_eqb Σ s S = true -> normal_form_eqb Σ nA nT = true ->
  (match A' with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i ui args md id, A' = tInd i ui args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_neutral Γ u s) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros nonproof red sorts forms nonproduct nonrecord
    [typeFuel [[mA cache] typeSuccess]] head neutral.
  pose proof (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (dn_type_red Σ Γ A A' nA s typeRed typeNormal) cache).1 as cacheForms.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'0.
  assert (computedForms : normal_form_eqb Σ mA nT = true).
  { eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact cacheForms|exact forms]. }
  destruct (computational_neutral_term_fuel Γ t u A A' mA s cache1 cache2
    n T S nT reference typeReference nonproof red sorts computedForms nonproduct nonrecord
    head neutral) as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mA
    (dn_type_red Σ Γ A A' mA s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma computational_type_before_reduction Γ A A' s n
    (red : deep_red_type Σ Γ A A' s) (normal : deep_type Σ Γ A' n s) :
  deep_type Σ Γ A n s.
Proof.
  destruct (type_head Γ A' n s normal) as [B [next endpoint]].
  depelim red. depelim next.
  apply (dn_type_red Σ Γ A B n s); [|exact endpoint].
  apply dn_red_type; [|exact next2].
  exact (PCUICDeepNormalDeterminism.whred_trans red1 next1).
Defined.

Lemma type_head_fuel_from_type_query Γ A s :
  whnf Σ Γ A -> query_fuel_bound wfΣ guards (task_type Γ A s) ->
  type_head_fuel_bound wfΣ guards Γ A s.
Proof.
  intros normal [fuel [result success]]. destruct fuel as [|fuel]; [discriminate|].
  change (normalize_type (run_normalization (sq wfΣ) guards fuel) Γ A s = Some result) in success.
  unfold normalize_type in success.
  destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ A)) as [head|]; [|discriminate].
  assert (endpoint : head.(head_term) = A).
  { exact (whred_from_whnf wfΣ Γ A _ normal head.(head_reduction)). }
  destruct head as [B red headNormal cache]. cbn in endpoint, success. subst B.
  exists fuel.
  destruct (normalize_type_head (run_normalization (sq wfΣ) guards fuel) Γ A s)
    as [[nf cert]|]; [discriminate|discriminate].
Defined.

Definition neutral_fuel_statement j : Type :=
  match j with
  | nj_neutral Γ t _ A s => forall nA, deep_type Σ Γ A nA s -> forall requested,
      normal_sort_eqb Σ s requested = true ->
      query_fuel_bound wfΣ guards (task_neutral Γ t requested)
  | _ => unit
  end.

Definition normal_term_fuel_statement j : Type :=
  match j with
  | nj_normal Γ t _ A _ s | nj_normal_whnf Γ t _ A _ s =>
      forall requested, normal_sort_eqb Σ s requested = true ->
      {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}
  | _ => unit
  end.

End NeutralFuel.
