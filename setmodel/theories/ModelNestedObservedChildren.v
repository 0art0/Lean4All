(* Distributed under the terms of the MIT license. *)
(** Recursive child reconstruction through noninjective observations. Family
    tags are retained because the universe bound may differ between families;
    raw arguments need not be recoverable from an observed index. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedGenericPositivity SupportedSpec ModelNestedTypedReconstruction.
Module ModelNestedObservedChildren (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTypedReconstruction.ModelNestedTypedReconstruction Z C.
Import L.
Set Default Goal Selector "!".
Definition telescope_observed_index (observe : nat -> list ZFSet -> ZFSet) j args :=
 ⟨tag j;observe j args⟩.
Lemma telescope_observed_index_family observe j k args args' :
 telescope_observed_index observe j args ≡ telescope_observed_index observe k args' -> j ≡ k.
Proof. intro same. exact (tag_inj _ _ (fstS (pair_inj _ _ _ _ same))). Qed.
Definition telescope_observed_candidate (observe : nat -> list ZFSet -> ZFSet)
 (Q : valuation -> nested_pred (ZFSet * ZFSet)) : vfam :=
 fun v j args x => Q v (telescope_observed_index observe j args,x).
Definition telescope_observed_children md w (Q : valuation -> nested_pred (ZFSet * ZFSet))
 : nested_pred (ZFSet * ZFSet) := fun ix =>
 exS nat (fun j => pfst (fst ix) ≡ tag j ∧ snd ix ∈ bbnd md (wabs md w) j ∧ Q (wabs md w) ix).
Lemma telescope_observed_children_exact md w observe Q j args x :
 telescope_observed_children md w Q (telescope_observed_index observe j args,x) ↔
 telescope_bounded_candidate md (telescope_observed_candidate observe Q) (wabs md w) j args x.
Proof.
 split.
 - intros [k [family [small present]]].
   have same : j ≡ k := tag_inj _ _ (trans (sym (pfst_pair _ _)) family).
   destruct same. apply ZFincomp. split; assumption.
 - intro member. apply ZFincomp in member as [small present]. exists j.
   split; [apply pfst_pair|]. split; assumption.
Qed.
Lemma telescope_observed_children_forward md w observe Q j args x :
 telescope_bounded_candidate md (telescope_observed_candidate observe Q) (wabs md w) j args x ->
 telescope_observed_children md w Q (telescope_observed_index observe j args,x).
Proof. exact (sndS (telescope_observed_children_exact md w observe Q j args x)). Qed.
Lemma telescope_observed_children_backward md w observe Q j args x :
 telescope_observed_children md w Q (telescope_observed_index observe j args,x) ->
 rebuilt_child md w (telescope_bounded_candidate md (telescope_observed_candidate observe Q)) j args x.
Proof.
 intro member. apply telescope_bounded_child.
 exact (fstS (telescope_observed_children_exact md w observe Q j args x) member).
Qed.
Lemma telescope_observed_candidate_ext md observe Q v j args args' :
 observe j args ≡ observe j args' ->
 forall x, telescope_bounded_candidate md (telescope_observed_candidate observe Q) v j args x ↔
 telescope_bounded_candidate md (telescope_observed_candidate observe Q) v j args' x.
Proof.
 intro same. have index := fequal (fun value => ⟨tag j;value⟩) same.
 intro x. split; intro member; apply ZFincomp in member as [small present]; apply ZFincomp; split; try exact small.
 - exact (transpS (fun i => Q v (i,x)) index present).
 - exact (transpS (fun i => Q v (i,x)) (sym index) present).
Qed.
Section ObservedChildren.
Context {cf : checker_flags} (Σ : global_env_ext)
 (kn : kername) (md : mutual_inductive_body) (g0 : genv) (observe : nat -> list ZFSet -> ZFSet)
 (Q : valuation -> nested_pred (ZFSet * ZFSet)).
Let R := telescope_observed_candidate observe Q.
Let bounded := telescope_bounded_candidate md R.
Context
 (hsnd : forall Γ t A, typing Σ Γ t A -> Pty Σ (gV g0 kn md bounded) Γ t A)
 (hconv : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ (gV g0 kn md bounded) Γ pb t u A)
 (informative : forall ind declaration body, declared_inductive Σ ind declaration body ->
   ind.(inductive_mind) = kn -> Sort.is_propositional body.(ind_sort) = false).

(** Observation-factored candidates discharge both directions even when raw
    argument lists differ. Source typing is still used in its original context. *)
Theorem telescope_checked_observed_source_equation
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 nb kinds T base w env u Matches ctor_tag result_ok
 (Γ : nat -> context) (sorts : nat -> list sort) (contexts : nat -> nat -> context)
 (Valid : nat -> ZFSet -> SProp)
 (local_typing : forall n i c, Valid n i -> c < kinds -> Matches i c ->
   tallD (base i) (w i) (QTf kn (base i) (w i) n nb u
     (fun j args => Valid n (telescope_observed_index observe j args))) (T c) (env i))
 n i : nb = #|md.(ind_bodies)| -> Valid n i ->
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md bounded) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_ok kn [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> forall q d,
   nth_error (T c) q = Some d -> d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
   (prod_ind_shape kn d.(decl_type) *
    generic_positive_argument_using abstracts Σ kn md [] (contexts c q) d.(decl_type))%type) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> sorts_local_ctx (lift_typing typing) Σ (Γ c) (List.rev (T c)) (sorts c)) ->
 satisfies (w i) (global_ext_constraints Σ) ->
 (forall c, c < kinds -> Matches i c -> sat_ctx (gV g0 kn md bounded) (w i) (env i) (Γ c)) ->
 forall x, telescope_source_operator kn kinds T w env Matches ctor_tag result_ok md g0 bounded (i,x) ↔
   telescope_selected_operator kn kinds T base w env (telescope_observed_index observe) Matches ctor_tag result_ok
     (telescope_observed_children md (w i) Q) (i,x).
Proof.
 intros count valid constants agreement independent positive lets checked hv environments x.
 eapply telescope_checked_generic_source_equation; try eassumption.
 - intros j args a. apply telescope_observed_children_forward.
 - intros j args a. apply telescope_observed_children_backward.
Qed.
End ObservedChildren.
End ModelNestedObservedChildren.
