(* Distributed under the terms of the MIT license. *)
(** Related closures.

   The completeness of the deep comparator is proved without a logical
   relation: the finite normalization derivations that [DeepNormalizationIn]
   provides are the well-founded structure. This file defines the syntactic
   relation the closure lemma of [COMPLETENESS_PLAN.md] (section 3) is about.

   Two terms are RELATED CLOSURES when they are instances [g.[σ]] and
   [g'.[σ']] of two open terms whose deep normal forms are equal for the
   comparator, under two substitutions that are pointwise related closures.
   Applications of related closures are related, which avoids merging the
   source contexts of a neutral head and of its arguments. The relation is
   finite data. It contains equality of normal forms (take the identity
   substitutions), it is symmetric, and it is closed under further
   instantiation by construction; none of this inverts a declarative
   conversion. The two sides live in their own contexts, since going under a
   binder produces [Δ ,, vass na A.[σ]] on one side and
   [Δ' ,, vass na' A'.[σ']] on the other. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICInstConv PCUICInstTyp PCUICOnFreeVars PCUICCases
  PCUICRenameConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal PCUICNormalRename
  PCUICNormalFormEquality PCUICNormalInst.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

Section Closures.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Two open terms, each in its own context, with deep normal forms that the
    comparator identifies: as relevant terms at types whose normal forms it
    also identifies, or as types. Proofs are not sources: their normal form
    only records their proposition, and they are related by a separate
    clause. A neutral is not a source on its own either: the function of a
    neutral application is only met inside a term or a type, where the
    application node records the normal forms of its domain and codomain. *)
Variant nf_related (Ξ Ξ' : context) (g g' : term) : Type :=
| nfr_term A A' n n' nA nA' s s' :
    Sort.is_prop s = false -> Sort.is_prop s' = false ->
    deep_normal Σ Ξ g n A nA s -> deep_normal Σ Ξ' g' n' A' nA' s' ->
    normal_form_eqb Σ n n' = true -> normal_form_eqb Σ nA nA' = true ->
    nf_related Ξ Ξ' g g'
| nfr_type n n' s s' :
    deep_type Σ Ξ g n s -> deep_type Σ Ξ' g' n' s' ->
    normal_form_eqb Σ n n' = true ->
    nf_related Ξ Ξ' g g'.

(** A proof: a term of a type that is a proposition. *)
Definition proof_at (Δ : context) (p : term) : Type :=
  ∑ P, typing Σ Δ p P × typing Σ Δ P (tSort sProp).

(** Related closures, between terms of [Δ] and terms of [Δ']. Proofs are
    related to proofs: a proof is never reduced by a derivation and its normal
    form only records its proposition, which the typing context of the proof
    relates. *)
Inductive clos_rel (Δ Δ' : context) : term -> term -> Type :=
| cr_rel i : clos_rel Δ Δ' (tRel i) (tRel i)
| cr_clos Ξ Ξ' g g' σ σ' :
    #|Ξ| = #|Ξ'| ->
    nf_related Ξ Ξ' g g' ->
    Σ ;;; Δ ⊢ σ : Ξ -> Σ ;;; Δ' ⊢ σ' : Ξ' ->
    (forall x, clos_rel Δ Δ' (σ x) (σ' x)) ->
    clos_rel Δ Δ' g.[σ] g'.[σ']
| cr_app f f' a a' :
    clos_rel Δ Δ' f f' -> clos_rel Δ Δ' a a' -> clos_rel Δ Δ' (tApp f a) (tApp f' a')
| cr_proj pr c c' : clos_rel Δ Δ' c c' -> clos_rel Δ Δ' (tProj pr c) (tProj pr c')
| cr_proof p p' : proof_at Δ p -> proof_at Δ' p' -> clos_rel Δ Δ' p p'
(* Matches and fixpoints are congruences too: a weak-head step of a stuck
   match happens inside its scrutinee, and one of a stuck fixpoint inside its
   recursive argument, so the relation has to survive a step there. The
   contexts are the syntactic ones, closed under the parameters as typing
   provides, which is what instantiation asks for. *)
| cr_case ci p p' c c' brs brs' :
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| p.(pcontext) ->
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p'.(pparams)| p'.(pcontext) ->
    clos_list Δ Δ' p.(pparams) p'.(pparams) ->
    clos_list Δ Δ' p.(pindices) p'.(pindices) ->
    normal_form_eqb Σ (normal_instance p.(puinst)) (normal_instance p'.(puinst)) = true ->
    All2 (fun d d' => (decl_name d).(binder_relevance) = (decl_name d').(binder_relevance))
      p.(pcontext) p'.(pcontext) ->
    wf_local Σ (Δ ,,, inst_case_predicate_context p) ->
    wf_local Σ (Δ' ,,, inst_case_predicate_context p') ->
    clos_rel (Δ ,,, inst_case_predicate_context p) (Δ' ,,, inst_case_predicate_context p')
      p.(preturn) p'.(preturn) ->
    clos_rel Δ Δ' c c' -> clos_brs Δ Δ' p p' brs brs' ->
    clos_rel Δ Δ' (tCase ci p c brs) (tCase ci p' c' brs')
| cr_fix mfix mfix' idx :
    clos_mfix Δ Δ' (fix_context mfix) (fix_context mfix') mfix mfix' ->
    clos_rel Δ Δ' (tFix mfix idx) (tFix mfix' idx)

(** Related lists of arguments. *)
with clos_list (Δ Δ' : context) : list term -> list term -> Type :=
| cl_nil : clos_list Δ Δ' [] []
| cl_cons a a' l l' :
    clos_rel Δ Δ' a a' -> clos_list Δ Δ' l l' -> clos_list Δ Δ' (a :: l) (a' :: l')

(** Related branches, in the contexts the two predicates give them. *)
with clos_brs (Δ Δ' : context) : predicate term -> predicate term ->
    list (branch term) -> list (branch term) -> Type :=
| cb_nil p p' : clos_brs Δ Δ' p p' [] []
| cb_cons p p' br br' brs brs' :
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| br.(bcontext) ->
    test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p'.(pparams)| br'.(bcontext) ->
    All2 (fun d d' => (decl_name d).(binder_relevance) = (decl_name d').(binder_relevance))
      br.(bcontext) br'.(bcontext) ->
    wf_local Σ (Δ ,,, inst_case_branch_context p br) ->
    wf_local Σ (Δ' ,,, inst_case_branch_context p' br') ->
    clos_rel (Δ ,,, inst_case_branch_context p br) (Δ' ,,, inst_case_branch_context p' br')
      br.(bbody) br'.(bbody) ->
    clos_brs Δ Δ' p p' brs brs' -> clos_brs Δ Δ' p p' (br :: brs) (br' :: brs')

(** Related mutual fixpoints, in the two fixpoint contexts. *)
with clos_mfix (Δ Δ' : context) : context -> context -> mfixpoint term -> mfixpoint term -> Type :=
| cm_nil Ξ Ξ' : clos_mfix Δ Δ' Ξ Ξ' [] []
| cm_cons Ξ Ξ' d d' ds ds' :
    (dname d).(binder_relevance) = (dname d').(binder_relevance) -> d.(rarg) = d'.(rarg) ->
    clos_rel Δ Δ' d.(dtype) d'.(dtype) ->
    wf_local Σ (Δ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') ->
    clos_rel (Δ ,,, Ξ) (Δ' ,,, Ξ') d.(dbody) d'.(dbody) ->
    clos_mfix Δ Δ' Ξ Ξ' ds ds' -> clos_mfix Δ Δ' Ξ Ξ' (d :: ds) (d' :: ds').

Scheme clos_rel_mut := Induction for clos_rel Sort Type
  with clos_list_mut := Induction for clos_list Sort Type
  with clos_brs_mut := Induction for clos_brs Sort Type
  with clos_mfix_mut := Induction for clos_mfix Sort Type.

(** Pointwise related substitutions. Entries beyond the source contexts are
    irrelevant; asking for all of them keeps the lemmas free of bounds, and the
    identity, the shifts, liftings and extensions all satisfy it. *)
Definition clos_sub (Δ Δ' : context) (σ σ' : nat -> term) : Type :=
  forall x, clos_rel Δ Δ' (σ x) (σ' x).

Lemma nf_related_sym {Ξ Ξ' g g'} : nf_related Ξ Ξ' g g' -> nf_related Ξ' Ξ g' g.
Proof using Type.
  intros [A A' n n' nA nA' s s' p p' h h' e eA|n n' s s' h h' e].
  - eapply nfr_term; [exact p'|exact p|exact h'|exact h| |]; now rw normal_form_eqb_sym.
  - eapply nfr_type; [exact h'|exact h|]; now rw normal_form_eqb_sym.
Qed.

Lemma All2_rel_sym {l l' : context} :
  All2 (fun d d' => (decl_name d).(binder_relevance) = (decl_name d').(binder_relevance)) l l' ->
  All2 (fun d d' => (decl_name d).(binder_relevance) = (decl_name d').(binder_relevance)) l' l.
Proof using Type.
  intro h. eapply All2_impl; [exact (All2_sym _ _ _ h)|]. intros x y e. now symmetry.
Qed.

Lemma clos_rel_sym {Δ Δ' t t'} : clos_rel Δ Δ' t t' -> clos_rel Δ' Δ t' t.
Proof using Type.
  intro h.
  induction h using clos_rel_mut with
    (P0 := fun Δ0 Δ0' l l' (_ : clos_list Δ0 Δ0' l l') => clos_list Δ0' Δ0 l' l)
    (P1 := fun Δ0 Δ0' p p' brs brs' (_ : clos_brs Δ0 Δ0' p p' brs brs') =>
      clos_brs Δ0' Δ0 p' p brs' brs)
    (P2 := fun Δ0 Δ0' Ξ Ξ' ds ds' (_ : clos_mfix Δ0 Δ0' Ξ Ξ' ds ds') =>
      clos_mfix Δ0' Δ0 Ξ' Ξ ds' ds).
  - apply cr_rel.
  - match goal with hn : nf_related _ _ _ _, el : #|_| = #|_| |- _ =>
      apply (cr_clos _ _ _ _ _ _ _ _ (eq_sym el) (nf_related_sym hn)); [assumption|assumption|] end.
    intro x. auto.
  - now apply cr_app.
  - now apply cr_proj.
  - now apply cr_proof.
  - apply cr_case; try assumption.
    + now rw normal_form_eqb_sym.
    + now apply All2_rel_sym.
  - now apply cr_fix.
  - apply cl_nil.
  - now apply cl_cons.
  - apply cb_nil.
  - apply cb_cons; try assumption. now apply All2_rel_sym.
  - apply cm_nil.
  - apply cm_cons; try assumption; now symmetry.
Qed.

(** The identity substitutions are related. *)
Lemma clos_sub_ids Δ Δ' : clos_sub Δ Δ' ids ids.
Proof using Type. intro x. apply cr_rel. Qed.

End Closures.

Section ClosureInst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A typing renaming is a typed substitution. *)
Lemma nren_well_subst {Γ Δ f} : wf_local Σ Γ -> nren (Σ := Σ) Γ Δ f ->
  Σ ;;; Δ ⊢ ren f : Γ.
Proof using wfΣ.
  intros wΓ h. pose proof h as [[wΔ u] [hinj hb]]. split.
  - intros x decl e.
    pose proof (ht := nren_typing h (type_Rel Σ Γ x decl wΓ e)). cbn in ht.
    rw rename_inst in ht. exact ht.
  - intros x decl e b hb0.
    destruct (u x decl eq_refl e) as (decl' & e' & _ & etype & ebody).
    left. exists (f x), decl'. split; [reflexivity|]. split; [exact e'|].
    rw hb0 in ebody. cbn in ebody. split.
    + rw -ebody. f_equal. rw rename_inst. apply inst_ext. intro i. reflexivity.
    + rw -etype rename_inst. apply inst_ext. intro i. reflexivity.
Qed.

(** A well-formed context extension stays well formed under a typed
    instantiation. *)
Lemma wf_local_inst_ctx {Δ Δ2 ρ} Ξ :
  wf_local Σ Δ -> Σ ;;; Δ ⊢ ρ : Δ2 -> wf_local Σ (Δ2 ,,, Ξ) ->
  wf_local Σ (Δ ,,, inst_context ρ Ξ).
Proof using wfΣ.
  intros w hρ. induction Ξ as [|d Ξ IH]; intro wx; [exact w|].
  pose proof (wp := wf_local_app_l Σ (Δ2 ,,, Ξ) [d] wx).
  pose proof (IHΞ := IH wp).
  rw inst_context_snoc. apply All_local_env_snoc; [exact IHΞ|].
  destruct (All_local_env_tip wx) as [_ hj].
  eapply (lift_typing_map (inst (⇑^#|Ξ| ρ)) (j_decl d)); [|reflexivity].
  eapply lift_typing_impl; [exact hj|]. intros t T HT.
  exact (type_inst IHΞ (PCUICInstConv.well_subst_ext Σ _ _ _ _
    (well_subst_app_up IHΞ hρ) up_Upn) HT).
Qed.

Lemma clos_mfix_length {Δ Δ' Ξ Ξ' ds ds'} :
  clos_mfix Σ Δ Δ' Ξ Ξ' ds ds' -> #|ds| = #|ds'|.
Proof using Type. intro h. induction h; cbn; [reflexivity|f_equal; assumption]. Qed.

(** The syntactic context of a predicate follows a renaming. *)
Lemma rename_case_pred_ctx f p :
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| p.(pcontext) ->
  inst_case_predicate_context (rename_predicate f p) =
  rename_context f (inst_case_predicate_context p).
Proof using Type.
  intro ht. rw /inst_case_predicate_context /= (rename_inst_case_context_wf _ _ _ _ ht). reflexivity.
Qed.

Lemma rename_case_branch_ctx f p br :
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| br.(bcontext) ->
  inst_case_branch_context (rename_predicate f p) (rename_branch f br) =
  rename_context f (inst_case_branch_context p br).
Proof using Type.
  intro ht. rw /inst_case_branch_context /= (rename_inst_case_context_wf _ _ _ _ ht). reflexivity.
Qed.

(** Related closures follow a typing renaming. This is the weakening the
    instantiation lemma needs for the entries of a substitution: going under
    the binders of a match or of a fixpoint lifts them. *)
Lemma clos_rel_rename {Γ Γ' t t'} (h : clos_rel Σ Γ Γ' t t') :
  forall Δ Δ' f, wf_local Σ Γ -> wf_local Σ Γ' ->
  nren (Σ := Σ) Γ Δ f -> nren (Σ := Σ) Γ' Δ' f ->
  clos_rel Σ Δ Δ' (rename f t) (rename f t').
Proof using wfΣ.
  revert Γ Γ' t t' h.
  refine (clos_rel_mut Σ _
    (fun Γ Γ' l l' (_ : clos_list Σ Γ Γ' l l') =>
      forall Δ Δ' f, wf_local Σ Γ -> wf_local Σ Γ' ->
      nren (Σ := Σ) Γ Δ f -> nren (Σ := Σ) Γ' Δ' f ->
      clos_list Σ Δ Δ' (map (rename f) l) (map (rename f) l'))
    (fun Γ Γ' p p' brs brs' (_ : clos_brs Σ Γ Γ' p p' brs brs') =>
      forall Δ Δ' f, wf_local Σ Γ -> wf_local Σ Γ' ->
      nren (Σ := Σ) Γ Δ f -> nren (Σ := Σ) Γ' Δ' f ->
      clos_brs Σ Δ Δ' (rename_predicate f p) (rename_predicate f p')
        (map (rename_branch f) brs) (map (rename_branch f) brs'))
    (fun Γ Γ' Ξ Ξ' ds ds' (_ : clos_mfix Σ Γ Γ' Ξ Ξ' ds ds') =>
      forall Δ Δ' f, #|Ξ| = #|Ξ'| -> wf_local Σ Γ -> wf_local Σ Γ' ->
      nren (Σ := Σ) Γ Δ f -> nren (Σ := Σ) Γ' Δ' f ->
      clos_mfix Σ Δ Δ' (rename_context f Ξ) (rename_context f Ξ')
        (map (map_def (rename f) (rename (shiftn #|Ξ| f))) ds)
        (map (map_def (rename f) (rename (shiftn #|Ξ'| f))) ds'))
    _ _ _ _ _ _ _ _ _ _ _ _ _).
  - (* a variable *)
    intros Γ Γ' i Δ Δ' f wΓ wΓ' hf hf'. cbn. apply cr_rel.
  - (* an instance of a source *)
    intros Γ Γ' Ξ Ξ' g g' σ σ' el hn hs hs' hc IH Δ Δ' f wΓ wΓ' hf hf'.
    assert (e1 : rename f (g.[σ]) = g.[σ ∘s ren f])
      by (rw (rename_inst f (g.[σ])); now rw inst_assoc).
    assert (e2 : rename f (g'.[σ']) = g'.[σ' ∘s ren f])
      by (rw (rename_inst f (g'.[σ'])); now rw inst_assoc).
    rw e1 e2.
    refine (cr_clos _ _ _ _ _ _ _ _ _ el hn _ _ _).
    + exact (well_subst_compose (fst (fst hf)) hs (nren_well_subst wΓ hf)).
    + exact (well_subst_compose (fst (fst hf')) hs' (nren_well_subst wΓ' hf')).
    + intro x. pose proof (IHx := IH x _ _ f wΓ wΓ' hf hf').
      rw (rename_inst f (σ x)) (rename_inst f (σ' x)) in IHx.
      unfold subst_compose. exact IHx.
  - (* an application *)
    intros Γ Γ' u u' a a' hu IHu ha IHa Δ Δ' f wΓ wΓ' hf hf'. cbn.
    apply cr_app; auto.
  - (* a projection *)
    intros Γ Γ' pr c c' hc IHc Δ Δ' f wΓ wΓ' hf hf'. cbn. apply cr_proj; auto.
  - (* a proof *)
    intros Γ Γ' q q' hq hq' Δ Δ' f wΓ wΓ' hf hf'. cbn. apply cr_proof.
    + destruct hq as (P & ht & hP). exists (rename f P).
      split; [exact (nren_typing hf ht)|exact (nren_typing hf hP)].
    + destruct hq' as (P & ht & hP). exists (rename f P).
      split; [exact (nren_typing hf' ht)|exact (nren_typing hf' hP)].
  - (* a match *)
    intros Γ Γ' ci p p' c c' brs brs' ht ht' hpars IHpars hinds IHinds eu ernames wp wp' hret IHret
      hscr IHscr hbrs IHbrs Δ Δ' f wΓ wΓ' hf hf'.
    pose proof (hfp := nren_app (inst_case_predicate_context p) hf wp).
    pose proof (hfp' := nren_app (inst_case_predicate_context p') hf' wp').
    rw !inst_case_predicate_context_length in hfp, hfp'.
    pose proof (elen := All2_length ernames). rw elen in hfp.
    cbn [rename]. apply cr_case.
    + cbn. rw length_map. exact ht.
    + cbn. rw length_map. exact ht'.
    + exact (IHpars _ _ f wΓ wΓ' hf hf').
    + exact (IHinds _ _ f wΓ wΓ' hf hf').
    + exact eu.
    + exact ernames.
    + rw (rename_case_pred_ctx f p ht). exact (fst (fst hfp)).
    + rw (rename_case_pred_ctx f p' ht'). exact (fst (fst hfp')).
    + rw (rename_case_pred_ctx f p ht) (rename_case_pred_ctx f p' ht'). cbn. rw elen.
      exact (IHret _ _ _ wp wp' hfp hfp').
    + exact (IHscr _ _ f wΓ wΓ' hf hf').
    + exact (IHbrs _ _ f wΓ wΓ' hf hf').
  - (* a fixpoint *)
    intros Γ Γ' mfix mfix' idx hm IHm Δ Δ' f wΓ wΓ' hf hf'.
    cbn [rename]. apply cr_fix. rw !rename_fix_context -!fix_context_length.
    exact (IHm _ _ f ltac:(rw !fix_context_length; exact (clos_mfix_length hm))
      wΓ wΓ' hf hf').
  - intros Γ Γ' Δ Δ' f wΓ wΓ' hf hf'. apply cl_nil.
  - intros Γ Γ' a a' l l' ha IHa hl IHl Δ Δ' f wΓ wΓ' hf hf'. cbn. apply cl_cons; auto.
  - intros Γ Γ' p p' Δ Δ' f wΓ wΓ' hf hf'. apply cb_nil.
  - (* a branch *)
    intros Γ Γ' p p' br br' brs brs' ht ht' ernames wb wb' hbody IHbody hrest IHrest
      Δ Δ' f wΓ wΓ' hf hf'.
    pose proof (hfb := nren_app (inst_case_branch_context p br) hf wb).
    pose proof (hfb' := nren_app (inst_case_branch_context p' br') hf' wb').
    rw !inst_case_branch_context_length in hfb, hfb'.
    pose proof (elen := All2_length ernames). rw elen in hfb.
    cbn [map]. apply cb_cons.
    + cbn. rw length_map. exact ht.
    + cbn. rw length_map. exact ht'.
    + exact ernames.
    + rw (rename_case_branch_ctx f p br ht). exact (fst (fst hfb)).
    + rw (rename_case_branch_ctx f p' br' ht'). exact (fst (fst hfb')).
    + rw (rename_case_branch_ctx f p br ht) (rename_case_branch_ctx f p' br' ht'). cbn. rw elen.
      exact (IHbody _ _ _ wb wb' hfb hfb').
    + exact (IHrest _ _ f wΓ wΓ' hf hf').
  - intros Γ Γ' Ξ Ξ' Δ Δ' f elx wΓ wΓ' hf hf'. apply cm_nil.
  - (* a definition of a fixpoint *)
    intros Γ Γ' Ξ Ξ' d d' ds ds' er ea htype IHtype wx wx' hbody IHbody hrest IHrest
      Δ Δ' f elx wΓ wΓ' hf hf'.
    pose proof (hfx := nren_app Ξ hf wx). pose proof (hfx' := nren_app Ξ' hf' wx').
    rw elx in hfx.
    cbn [map]. rw elx. apply cm_cons.
    + exact er.
    + exact ea.
    + exact (IHtype _ _ f wΓ wΓ' hf hf').
    + exact (fst (fst hfx)).
    + exact (fst (fst hfx')).
    + exact (IHbody _ _ _ wx wx' hfx hfx').
    + pose proof (r := IHrest Δ Δ' f elx wΓ wΓ' hf hf'). rw elx in r. exact r.
Qed.

(** The syntactic contexts of a predicate follow an instantiation. *)
Lemma inst_case_pred_ctx ρ p :
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| p.(pcontext) ->
  inst_case_predicate_context (inst_predicate ρ p) =
  inst_context ρ (inst_case_predicate_context p).
Proof using Type.
  intro ht. rw /inst_case_predicate_context /= (inst_inst_case_context_wf ρ _ _ _ ht). reflexivity.
Qed.

Lemma inst_case_branch_ctx ρ p br :
  test_context_k (fun k => on_free_vars (closedP k xpredT)) #|p.(pparams)| br.(bcontext) ->
  inst_case_branch_context (inst_predicate ρ p) (inst_branch ρ br) =
  inst_context ρ (inst_case_branch_context p br).
Proof using Type.
  intro ht. rw /inst_case_branch_context /= (inst_inst_case_context_wf ρ _ _ _ ht). reflexivity.
Qed.

(** Related substitutions stay related under two context extensions of the
    same length: their entries are lifted, which is the renaming lemma. *)
Lemma clos_sub_up_ext {Δ Δ' ρ ρ'} Ξ Ξ' n :
  #|Ξ| = n -> #|Ξ'| = n -> wf_local Σ Δ -> wf_local Σ Δ' ->
  wf_local Σ (Δ ,,, Ξ) -> wf_local Σ (Δ' ,,, Ξ') -> clos_sub Σ Δ Δ' ρ ρ' ->
  clos_sub Σ (Δ ,,, Ξ) (Δ' ,,, Ξ') (up n ρ) (up n ρ').
Proof using wfΣ.
  intros e e' w w' wx wx' hs x. unfold up. destruct (n <=? x); [|apply cr_rel].
  assert (h1 : nren (Σ := Σ) Δ (Δ ,,, Ξ) (Nat.add n)).
  { eapply nren_ext; [|exact (nren_weaken wx)].
    intro i. rw /lift_renaming /= e. reflexivity. }
  assert (h2 : nren (Σ := Σ) Δ' (Δ' ,,, Ξ') (Nat.add n)).
  { eapply nren_ext; [|exact (nren_weaken wx')].
    intro i. rw /lift_renaming /= e'. reflexivity. }
  exact (clos_rel_rename (hs (x - n)) _ _ _ w w' h1 h2).
Qed.

(** Related closures are closed under related instantiation. *)
Lemma clos_rel_inst {Δ2 Δ2' Δ Δ' ρ ρ' t t'} :
  wf_local Σ Δ -> wf_local Σ Δ' ->
  Σ ;;; Δ ⊢ ρ : Δ2 -> Σ ;;; Δ' ⊢ ρ' : Δ2' -> clos_sub Σ Δ Δ' ρ ρ' ->
  clos_rel Σ Δ2 Δ2' t t' -> clos_rel Σ Δ Δ' t.[ρ] t'.[ρ'].
Proof using wfΣ.
  intros w w' hρ hρ' hs h. revert Δ Δ' ρ ρ' w w' hρ hρ' hs.
  revert Δ2 Δ2' t t' h.
  refine (clos_rel_mut Σ _
    (fun Γ Γ' l l' (_ : clos_list Σ Γ Γ' l l') =>
      forall Δ Δ' ρ ρ', wf_local Σ Δ -> wf_local Σ Δ' ->
      Σ ;;; Δ ⊢ ρ : Γ -> Σ ;;; Δ' ⊢ ρ' : Γ' -> clos_sub Σ Δ Δ' ρ ρ' ->
      clos_list Σ Δ Δ' (map (inst ρ) l) (map (inst ρ') l'))
    (fun Γ Γ' p p' brs brs' (_ : clos_brs Σ Γ Γ' p p' brs brs') =>
      forall Δ Δ' ρ ρ', wf_local Σ Δ -> wf_local Σ Δ' ->
      Σ ;;; Δ ⊢ ρ : Γ -> Σ ;;; Δ' ⊢ ρ' : Γ' -> clos_sub Σ Δ Δ' ρ ρ' ->
      clos_brs Σ Δ Δ' (inst_predicate ρ p) (inst_predicate ρ' p')
        (map (inst_branch ρ) brs) (map (inst_branch ρ') brs'))
    (fun Γ Γ' Ξ Ξ' ds ds' (_ : clos_mfix Σ Γ Γ' Ξ Ξ' ds ds') =>
      forall Δ Δ' ρ ρ', #|Ξ| = #|Ξ'| -> wf_local Σ Δ -> wf_local Σ Δ' ->
      Σ ;;; Δ ⊢ ρ : Γ -> Σ ;;; Δ' ⊢ ρ' : Γ' -> clos_sub Σ Δ Δ' ρ ρ' ->
      clos_mfix Σ Δ Δ' (inst_context ρ Ξ) (inst_context ρ' Ξ')
        (map (map_def (inst ρ) (inst (up #|Ξ| ρ))) ds)
        (map (map_def (inst ρ') (inst (up #|Ξ'| ρ'))) ds'))
    _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros Γ Γ' i Δ Δ' ρ ρ' w w' hρ hρ' hs. exact (hs i).
  - intros Γ Γ' Ξ Ξ' g g' σ σ' el hn hσ hσ' hc IH Δ Δ' ρ ρ' w w' hρ hρ' hs.
    rw !inst_assoc.
    exact (cr_clos Σ Δ Δ' Ξ Ξ' g g' _ _ el hn
      (well_subst_compose w hσ hρ) (well_subst_compose w' hσ' hρ')
      (fun x => IH x Δ Δ' ρ ρ' w w' hρ hρ' hs)).
  - intros Γ Γ' u u' a a' hu IHu ha IHa Δ Δ' ρ ρ' w w' hρ hρ' hs. cbn.
    apply cr_app; auto.
  - intros Γ Γ' pr c c' hc IHc Δ Δ' ρ ρ' w w' hρ hρ' hs. cbn. apply cr_proj; auto.
  - intros Γ Γ' q q' hq hq' Δ Δ' ρ ρ' w w' hρ hρ' hs. apply cr_proof.
    + destruct hq as (P & ht & hP). exists P.[ρ].
      split; [exact (type_inst w hρ ht)|exact (type_inst w hρ hP)].
    + destruct hq' as (P & ht & hP). exists P.[ρ'].
      split; [exact (type_inst w' hρ' ht)|exact (type_inst w' hρ' hP)].
  - (* a match *)
    intros Γ Γ' ci p p' c c' brs brs' ht ht' hpars IHpars hinds IHinds eu ernames wp wp' hret IHret
      hscr IHscr hbrs IHbrs Δ Δ' ρ ρ' w w' hρ hρ' hs.
    pose proof (elen := All2_length ernames).
    pose proof (wq := wf_local_inst_ctx (inst_case_predicate_context p) w hρ wp).
    pose proof (wq' := wf_local_inst_ctx (inst_case_predicate_context p') w' hρ' wp').
    cbn [inst]. apply cr_case.
    + cbn. rw length_map. exact ht.
    + cbn. rw length_map. exact ht'.
    + exact (IHpars _ _ _ _ w w' hρ hρ' hs).
    + exact (IHinds _ _ _ _ w w' hρ hρ' hs).
    + exact eu.
    + exact ernames.
    + rw (inst_case_pred_ctx ρ p ht). exact wq.
    + rw (inst_case_pred_ctx ρ' p' ht'). exact wq'.
    + assert (en' : #|inst_case_predicate_context p'| = #|inst_case_predicate_context p|)
        by (rw !inst_case_predicate_context_length; now rw elen).
      rw (inst_case_pred_ctx ρ p ht) (inst_case_pred_ctx ρ' p' ht'). cbn.
      rw -(inst_case_predicate_context_length p) -(inst_case_predicate_context_length p') en'.
      refine (IHret _ _ _ _ wq wq' (well_subst_app_up wq hρ) _ _).
      * rw -en'. exact (well_subst_app_up wq' hρ').
      * exact (clos_sub_up_ext _ _ _ (PCUICInstConv.inst_context_length _ _)
          (eq_trans (PCUICInstConv.inst_context_length _ _) en') w w' wq wq' hs).
    + exact (IHscr _ _ _ _ w w' hρ hρ' hs).
    + exact (IHbrs _ _ _ _ w w' hρ hρ' hs).
  - (* a fixpoint *)
    intros Γ Γ' mfix mfix' idx hm IHm Δ Δ' ρ ρ' w w' hρ hρ' hs.
    cbn [inst]. apply cr_fix. rw !PCUICInstConv.inst_fix_context_up -!fix_context_length.
    exact (IHm _ _ _ _ ltac:(rw !fix_context_length; exact (clos_mfix_length hm))
      w w' hρ hρ' hs).
  - intros Γ Γ' Δ Δ' ρ ρ' w w' hρ hρ' hs. apply cl_nil.
  - intros Γ Γ' a a' l l' ha IHa hl IHl Δ Δ' ρ ρ' w w' hρ hρ' hs. cbn.
    apply cl_cons; auto.
  - intros Γ Γ' p p' Δ Δ' ρ ρ' w w' hρ hρ' hs. apply cb_nil.
  - (* a branch *)
    intros Γ Γ' p p' br br' brs brs' ht ht' ernames wb wb' hbody IHbody hrest IHrest
      Δ Δ' ρ ρ' w w' hρ hρ' hs.
    pose proof (elen := All2_length ernames).
    pose proof (wq := wf_local_inst_ctx (inst_case_branch_context p br) w hρ wb).
    pose proof (wq' := wf_local_inst_ctx (inst_case_branch_context p' br') w' hρ' wb').
    cbn [map]. apply cb_cons.
    + cbn. rw length_map. exact ht.
    + cbn. rw length_map. exact ht'.
    + exact ernames.
    + rw (inst_case_branch_ctx ρ p br ht). exact wq.
    + rw (inst_case_branch_ctx ρ' p' br' ht'). exact wq'.
    + assert (en' : #|inst_case_branch_context p' br'| = #|inst_case_branch_context p br|)
        by (rw !inst_case_branch_context_length; now rw elen).
      rw (inst_case_branch_ctx ρ p br ht) (inst_case_branch_ctx ρ' p' br' ht'). cbn.
      rw -(inst_case_branch_context_length p br) -(inst_case_branch_context_length p' br') en'.
      refine (IHbody _ _ _ _ wq wq' (well_subst_app_up wq hρ) _ _).
      * rw -en'. exact (well_subst_app_up wq' hρ').
      * exact (clos_sub_up_ext _ _ _ (PCUICInstConv.inst_context_length _ _)
          (eq_trans (PCUICInstConv.inst_context_length _ _) en') w w' wq wq' hs).
    + exact (IHrest _ _ _ _ w w' hρ hρ' hs).
  - intros Γ Γ' Ξ Ξ' Δ Δ' ρ ρ' elx w w' hρ hρ' hs. apply cm_nil.
  - (* a definition of a fixpoint *)
    intros Γ Γ' Ξ Ξ' d d' ds ds' er ea htype IHtype wx wx' hbody IHbody hrest IHrest
      Δ Δ' ρ ρ' elx w w' hρ hρ' hs.
    pose proof (wq := wf_local_inst_ctx Ξ w hρ wx).
    pose proof (wq' := wf_local_inst_ctx Ξ' w' hρ' wx').
    cbn [map]. apply cm_cons.
    + exact er.
    + exact ea.
    + exact (IHtype _ _ _ _ w w' hρ hρ' hs).
    + exact wq.
    + exact wq'.
    + refine (IHbody _ _ _ _ wq wq' (well_subst_app_up wq hρ) _ _).
      * exact (well_subst_app_up wq' hρ').
      * rw -elx. exact (clos_sub_up_ext _ _ _ (PCUICInstConv.inst_context_length _ _)
          (eq_trans (PCUICInstConv.inst_context_length _ _) (eq_sym elx)) w w' wq wq' hs).
    + exact (IHrest Δ Δ' ρ ρ' elx w w' hρ hρ' hs).
Qed.

(** An equal normal form, as a closure under the identity. *)
Lemma clos_rel_of_nf {Δ Δ' g g'} :
  #|Δ| = #|Δ'| -> nf_related Σ Δ Δ' g g' ->
  Σ ;;; Δ ⊢ ids : Δ -> Σ ;;; Δ' ⊢ ids : Δ' -> clos_rel Σ Δ Δ' g g'.
Proof using Type.
  intros el hn hi hi'.
  pose proof (cr_clos Σ Δ Δ' Δ Δ' g g' ids ids el hn hi hi' (clos_sub_ids Σ Δ Δ')) as h.
  now rw !subst_ids in h.
Qed.

(** Extension by a related pair. *)
Lemma clos_sub_cons {Δ Δ' a a' σ σ'} :
  clos_rel Σ Δ Δ' a a' -> clos_sub Σ Δ Δ' σ σ' -> clos_sub Σ Δ Δ' (a ⋅ σ) (a' ⋅ σ').
Proof using Type. intros ha hs [|x]; [exact ha|exact (hs x)]. Qed.

(** Weakening by one declaration, as a typed substitution. *)
Lemma well_subst_shift {Δ d} : wf_local Σ (Δ ,, d) -> Σ ;;; Δ ,, d ⊢ ↑ : Δ.
Proof using Type.
  intro w. split.
  - intros x decl hn. unfold shift. eapply meta_conv.
    + eapply type_Rel; [exact w|]. cbn. exact hn.
    + now sigma.
  - intros x decl hn b hb. left. exists (S x), decl. unfold shift.
    repeat split; [exact hn| |].
    + rw hb. cbn. f_equal. rw rename_inst. apply inst_ext. now sigma.
    + rw rename_inst. apply inst_ext. now sigma.
Qed.

Lemma clos_rel_shift {Δ Δ' d d' t t'} :
  wf_local Σ (Δ ,, d) -> wf_local Σ (Δ' ,, d') ->
  clos_rel Σ Δ Δ' t t' -> clos_rel Σ (Δ ,, d) (Δ' ,, d') t.[↑] t'.[↑].
Proof using wfΣ.
  intros w w'. apply (clos_rel_inst w w' (well_subst_shift w) (well_subst_shift w')).
  intro x. apply cr_rel.
Qed.

(** Lifting under a pair of binders. *)
Lemma clos_sub_up {Δ Δ' d d' σ σ'} :
  wf_local Σ (Δ ,, d) -> wf_local Σ (Δ' ,, d') ->
  clos_sub Σ Δ Δ' σ σ' -> clos_sub Σ (Δ ,, d) (Δ' ,, d') (⇑ σ) (⇑ σ').
Proof using wfΣ.
  intros w w' hs [|x]; [apply cr_rel|].
  unfold up, subst_compose. cbn. exact (clos_rel_shift w w' (hs x)).
Qed.

End ClosureInst.
