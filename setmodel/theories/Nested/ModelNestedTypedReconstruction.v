(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect MetaRocq.Utils.utils MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory.
Require MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.NestedGenericPositivity.
Require MetaRocq.SetModel.SupportedSpec.
(** Readiness of recursive function reconstruction from source typing.
    Recursive conclusions must name informative inductives. Propositional
    product annotations are handled semantically, without reducing proofs. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory SupportedSpec NestedGenericPositivity ModelNestedTelescopeReconstruction.
Module ModelNestedTypedReconstruction (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTelescopeReconstruction.ModelNestedTelescopeReconstruction Z C.
Import L.
Set Default Goal Selector "!".
Lemma recursive_universe_not_propositions n : 𝕍 n ≡ 𝒫 oneS -> FalseS.
Proof.
 intro same.
 have small := setSingl_sorting (oneS_in_univ n).
 have power : setSingl oneS ∈ 𝒫 oneS := transpS (fun U => setSingl oneS ∈ U) same small.
 have subset := fstS (ZFinpower oneS (setSingl oneS)) power.
 have self : oneS ∈ oneS := subset oneS (sndS (inSetSingl oneS oneS) (eqS_refl _)).
 exact (singl_not_empty ∅ (fstS (in_oneS oneS) self)).
Qed.
Lemma recursive_sort_conflict v s t : Sort.is_propositional s = true ->
 Sort.is_propositional t = false -> interp_sort v s ≡ interp_sort v t -> FalseS.
Proof.
 intros hs ht same. rw (interp_sort_prop v s hs) (interp_sort_relevant' v t ht) in same.
 exact (recursive_universe_not_propositions _ (sym same)).
Qed.
Lemma recursive_strong_field_shape kn md t : rec_concl_strong kn md t -> prod_ind_shape kn t.
Proof.
 induction t; cbn [rec_concl_strong prod_ind_shape]; try discriminate.
 - intro valid. apply andb_prop in valid as [_ valid]. exact (IHt2 valid).
 - intro valid. apply andb_prop in valid as [prefix valid].
   apply andb_true_intro. split; [exact prefix|exact (IHt3 valid)].
 - intro valid. repeat (apply andb_prop in valid as [valid _]). exact valid.
Qed.
Lemma recursive_strong_telescope_shapes kn md recs T : rec_args_strong kn md recs T ->
 Forall (fun d => match d.(decl_body) with
   | Some _ => True
   | None => no_ind_occ kn d.(decl_type) = false -> prod_ind_shape kn d.(decl_type)
   end) T.
Proof.
 induction T as [|d T IH] in recs |- *; intro valid; constructor.
 - destruct (rec_args_cons _ _ _ _ _ valid) as [_ [_ [head _]]].
   destruct d.(decl_body); [exact I|]. intro absent.
   exact (recursive_strong_field_shape _ _ _ (head absent)).
 - destruct (rec_args_cons _ _ _ _ _ valid) as [_ [_ [_ tail]]]. exact (IH _ tail).
Qed.
Lemma recursive_declared_block_informative {cf : checker_flags}
 (Σ : global_env_ext) kn md (wfΣ : wf Σ) :
 declared_minductive Σ kn md -> rel_block kn md ->
 forall ind declaration body, declared_inductive Σ ind declaration body ->
 ind.(inductive_mind) = kn -> Sort.is_propositional body.(ind_sort) = false.
Proof.
 intros declared relevant ind declaration body [other member] owner.
 pose proof (declared_minductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
 pose proof (declared_minductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) other) as lookup'.
 unfold declared_minductive_gen in lookup,lookup'. rw owner lookup in lookup'.
 injection lookup' as same. subst declaration.
 exact (proj1 (rel_block_body _ _ _ _ relevant member)).
Qed.
Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv)
 (hsnd : forall Γ t A, typing Σ Γ t A -> Pty Σ g Γ t A)
 (hconv : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A)
 (owner : kername)
 (informative : forall ind md body, declared_inductive Σ ind md body ->
    ind.(inductive_mind) = owner -> Sort.is_propositional body.(ind_sort) = false).
(** Stated at an arbitrary type interpreted as a propositional sort, so the
    let case (admitted by upstream [prod_ind_shape]) can read the body's type
    in the extended environment. *)
Lemma recursive_proposition_inhabited_at t Γ A s : prod_ind_shape owner t ->
 Σ ⨾ Γ ⊢ t : A -> Sort.is_propositional s = true ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 interp g v E A ≡ interp_sort v s ->
 ∅ ∈ interp g v E t.
Proof.
 induction t in Γ,A,s |- *; cbn [prod_ind_shape]; try discriminate.
 - intros shape typed prop v E hv hE hA.
   destruct (prod_inv Σ g hsnd hconv _ _ _ _ _ _ _ typed) as [domain [codomain [sort_eq]]].
   destruct (Sort.is_propositional sB) eqn:body_prop.
   + cbn [interp]. rw body_prop. apply empty_in_propPi. intros a ha.
     apply (IHt2 _ _ sB shape codomain body_prop v (scons a E) hv).
     * cbn. split; [exact hE|split; [exact ha|exact ttS]].
     * cbn. reflexivity.
   + have result_prop : Sort.is_propositional (Sort.sort_of_product sA sB) = false.
     { now rw sort_of_product_propositional. }
     destruct (recursive_sort_conflict v s _ prop result_prop (trans (sym hA) (sort_eq v E hv hE))).
 - intros shape typed prop v E hv hE hA. apply andb_prop in shape as [_ body_shape].
   destruct (let_inv Σ g hsnd hconv _ _ _ _ _ _ _ _ typed) as [value [body [result]]].
   destruct (hsnd _ _ _ value) as [_ [value_sem]].
   cbn [interp].
   apply (IHt3 _ _ s body_shape body prop v (scons (interp g v E t1) E) hv).
   + cbn. split; [exact hE|split; [exact (value_sem v E hv hE)|reflexivity]].
   + exact (trans (sym (result v E hv hE)) hA).
 - intros owner_eq typed prop v E hv hE hA.
   destruct (ind_inv Σ g hsnd hconv _ _ _ _ _ typed) as [md [body [declared [instance_ok [arguments [sort_eq]]]]]].
   have relevant : Sort.is_propositional (subst_instance_sort ui body.(ind_sort)) = false.
   { apply eqb_eq in owner_eq. have hr := informative _ _ _ declared owner_eq.
     destruct body.(ind_sort); cbn in *; assumption. }
   destruct (recursive_sort_conflict v s _ prop relevant (trans (sym hA) (sort_eq v E hv hE))).
Qed.
Lemma recursive_proposition_inhabited t Γ s : prod_ind_shape owner t ->
 Σ ⨾ Γ ⊢ t : tSort s -> Sort.is_propositional s = true ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 ∅ ∈ interp g v E t.
Proof.
 intros shape typed prop v E hv hE.
 apply (recursive_proposition_inhabited_at _ _ _ s shape typed prop v E hv hE).
 cbn. reflexivity.
Qed.
Theorem recursive_typed_rebuild_ready t Γ A : prod_ind_shape owner t -> Σ ⨾ Γ ⊢ t : A ->
 forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ -> recursive_rebuild_ready g v t E.
Proof.
 induction t in Γ,A |- *; cbn [prod_ind_shape]; try discriminate; [| |intros; exact ttS].
 2: { (* Upstream [prod_ind_shape] admits lets with owner-free value and type. *)
   intros shape typed v E hv hE. apply andb_prop in shape as [_ body_shape].
   destruct (let_inv Σ g hsnd hconv _ _ _ _ _ _ _ _ typed) as [value [body _]].
   destruct (hsnd _ _ _ value) as [_ [value_sem]].
   cbn [recursive_rebuild_ready].
   exact (IHt3 _ _ body_shape body v (scons (interp g v E t1) E) hv
     ltac:(cbn; split; [exact hE|split; [exact (value_sem v E hv hE)|reflexivity]])). }
 intros shape typed v E hv hE.
 destruct (prod_inv Σ g hsnd hconv _ _ _ _ _ _ _ typed) as [domain [codomain _]].
 destruct (hsnd _ _ _ codomain) as [_ [body_sort]].
 cbn [recursive_rebuild_ready]. destruct (Sort.is_propositional sB) eqn:body_prop.
 - intros a ha. apply (recursive_proposition_inhabited _ _ _ shape codomain body_prop v (scons a E) hv).
   cbn. split; [exact hE|split; [exact ha|exact ttS]].
 - split.
   + intros a ha x hx. refine (ZFuniv_trans _ _ _ hx _).
     apply (lvl_product_cod v sA sB); [exact body_prop|].
     exact (body_sort v (scons a E) hv ltac:(cbn; split; [exact hE|split; [exact ha|exact ttS]])).
   + intros a ha. exact (IHt2 _ _ shape codomain v (scons a E) hv
       ltac:(cbn; split; [exact hE|split; [exact ha|exact ttS]])).
Qed.
Theorem recursive_typed_cur_membership t Γ A v E h :
 prod_ind_shape owner t -> Σ ⨾ Γ ⊢ t : A ->
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 (∀ e ∈ dset g v t E, h e ∈ interp g v (denv g v t E e) (dconcl t)) ->
 cur g v t E h ∈ interp g v E t.
Proof.
 intros shape typed hv hE children. apply recursive_cur_membership; [|exact children].
 exact (recursive_typed_rebuild_ready _ _ _ shape typed v E hv hE).
Qed.
Theorem recursive_typed_telescope_ready Γ Δ sorts v E :
 sorts_local_ctx (lift_typing typing) Σ Γ Δ sorts ->
 Forall (fun d => match d.(decl_body) with
   | Some _ => True
   | None => no_ind_occ owner d.(decl_type) = false -> prod_ind_shape owner d.(decl_type)
   end) (List.rev Δ) ->
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 tallD g v (fun ty env => no_ind_occ owner ty = false -> recursive_rebuild_ready g v ty env) (List.rev Δ) E.
Proof.
 intros checked shapes hv hE.
 assert (ready : tallD g v (fun ty env => prod_ind_shape owner ty -> recursive_rebuild_ready g v ty env) (List.rev Δ) E).
 { refine (sorts_ctx_tallD Σ g hsnd _ Γ Δ sorts checked v hv _ E hE).
   intros Γ' t s typed present env satisfied shape.
   exact (recursive_typed_rebuild_ready _ _ _ shape typed v env hv satisfied). }
 clear hE. revert E ready. induction shapes as [|d rest head shapes IH]; intros E ready; [exact ttS|].
 destruct d as [na [value|] ty sd]; cbn in head,ready |- *.
 - exact (IH _ ready).
 - split; [intro absent; exact (fstS ready (head absent))|].
   intros a ha. exact (IH _ (sndS ready a ha)).
Qed.
Corollary recursive_checked_telescope_ready md recs Γ Δ sorts v E :
 sorts_local_ctx (lift_typing typing) Σ Γ Δ sorts ->
 rec_args_strong owner md recs (List.rev Δ) ->
 satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
 tallD g v (fun ty env => no_ind_occ owner ty = false -> recursive_rebuild_ready g v ty env) (List.rev Δ) E.
Proof.
 intros checked shape hv hE.
 exact (recursive_typed_telescope_ready _ _ _ _ _ checked
   (recursive_strong_telescope_shapes _ _ _ _ shape) hv hE).
Qed.
End Typed.
Section SelectedStep.
Context {cf : checker_flags} (Σ : global_env_ext)
 (kn : kername) (md : mutual_inductive_body) (g0 : genv) (R : vfam)
 (hsnd : forall Γ t A, typing Σ Γ t A -> Pty Σ (gV g0 kn md R) Γ t A)
 (hconv : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ (gV g0 kn md R) Γ  t u A)
 (informative : forall ind declaration body, declared_inductive Σ ind declaration body ->
   ind.(inductive_mind) = kn -> Sort.is_propositional body.(ind_sort) = false).
Theorem telescope_checked_selected_source_step kinds T base w env encode Matches ctor_tag result_ok
 (Γ : nat -> context) (sorts : nat -> list sort) Q i x :
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_strong kn md [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> sorts_local_ctx (lift_typing typing) Σ (Γ c) (List.rev (T c)) (sorts c)) ->
 satisfies (w i) (global_ext_constraints Σ) ->
 (forall c, c < kinds -> Matches i c -> sat_ctx (gV g0 kn md R) (w i) (env i) (Γ c)) ->
 (forall j args a, Q (encode j args,a) -> rebuilt_child md (w i) R j args a) ->
 telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,x) ->
 telescope_source_operator kn kinds T w env Matches ctor_tag result_ok md g0 R (i,x).
Proof.
 intros constants agreement independent lets checked hv contexts children selected.
 apply (telescope_selected_source_step kn kinds T base w env encode Matches ctor_tag result_ok md g0 R Q i x
   constants agreement independent lets); [|exact children|exact selected].
 intros c bound matched.
 have shape : rec_args_strong kn md [] (List.rev (List.rev (T c))).
 { rw List.rev_involutive. exact (independent c bound matched). }
 have ready := recursive_checked_telescope_ready Σ (gV g0 kn md R) hsnd hconv kn informative
    md [] (Γ c) (List.rev (T c)) (sorts c) (w i) (env i)
    (checked c bound matched) shape hv (contexts c bound matched).
 now rw List.rev_involutive in ready.
Qed.
Theorem telescope_checked_source_selected_equation nb kinds T base w env u encode Matches ctor_tag result_ok
 (Γ : nat -> context) (sorts : nat -> list sort)
 (Valid : nat -> ZFSet -> SProp)
 (local_typing : forall n i c, Valid n i -> c < kinds -> Matches i c ->
   tallD (base i) (w i) (QTf kn (base i) (w i) n nb u (fun j args => Valid n (encode j args))) (T c) (env i))
 Q n i : nb = #|md.(ind_bodies)| -> Valid n i ->
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_strong kn md [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> sorts_local_ctx (lift_typing typing) Σ (Γ c) (List.rev (T c)) (sorts c)) ->
 satisfies (w i) (global_ext_constraints Σ) ->
 (forall c, c < kinds -> Matches i c -> sat_ctx (gV g0 kn md R) (w i) (env i) (Γ c)) ->
 (forall j args a, R (wabs md (w i)) j args a -> Q (encode j args,a)) ->
 (forall j args a, Q (encode j args,a) -> rebuilt_child md (w i) R j args a) ->
 forall x, telescope_source_operator kn kinds T w env Matches ctor_tag result_ok md g0 R (i,x) ↔
   telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,x).
Proof.
 intros count valid constants agreement independent lets checked hv contexts forward backward x.
 apply (telescope_source_selected_equation kn nb kinds T base w env u encode Matches ctor_tag result_ok
   md g0 R Valid local_typing Q n i count valid constants agreement independent lets);
   [|exact forward|exact backward].
 intros c bound matched.
 have shape : rec_args_strong kn md [] (List.rev (List.rev (T c))).
 { rw List.rev_involutive. exact (independent c bound matched). }
 have ready := recursive_checked_telescope_ready Σ (gV g0 kn md R) hsnd hconv kn informative
    md [] (Γ c) (List.rev (T c)) (sorts c) (w i) (env i)
    (checked c bound matched) shape hv (contexts c bound matched).
 now rw List.rev_involutive in ready.
Qed.
(** Source typing supplies reconstruction readiness, while generic positivity
    supplies the strong field shape in the plain product fragment. *)
Theorem telescope_checked_generic_source_equation
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 nb kinds T base w env u encode Matches ctor_tag result_ok
 (Γ : nat -> context) (sorts : nat -> list sort) (contexts : nat -> nat -> context)
 (Valid : nat -> ZFSet -> SProp)
 (local_typing : forall n i c, Valid n i -> c < kinds -> Matches i c ->
   tallD (base i) (w i) (QTf kn (base i) (w i) n nb u (fun j args => Valid n (encode j args))) (T c) (env i))
 Q n i : nb = #|md.(ind_bodies)| -> Valid n i ->
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (base i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (base i) ->
 (forall c, c < kinds -> Matches i c -> rec_args_ok kn [] (T c)) ->
 (forall c, c < kinds -> Matches i c -> forall q d,
   nth_error (T c) q = Some d -> d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
   (prod_ind_shape kn d.(decl_type) *
    generic_positive_argument_using abstracts Σ kn md [] (contexts c q) d.(decl_type))%type) ->
 (forall c, c < kinds -> Matches i c -> Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c)) ->
 (forall c, c < kinds -> Matches i c -> sorts_local_ctx (lift_typing typing) Σ (Γ c) (List.rev (T c)) (sorts c)) ->
 satisfies (w i) (global_ext_constraints Σ) ->
 (forall c, c < kinds -> Matches i c -> sat_ctx (gV g0 kn md R) (w i) (env i) (Γ c)) ->
 (forall j args a, R (wabs md (w i)) j args a -> Q (encode j args,a)) ->
 (forall j args a, Q (encode j args,a) -> rebuilt_child md (w i) R j args a) ->
 forall x, telescope_source_operator kn kinds T w env Matches ctor_tag result_ok md g0 R (i,x) ↔
   telescope_selected_operator kn kinds T base w env encode Matches ctor_tag result_ok Q (i,x).
Proof.
 intros count valid constants agreement independent positive lets checked hv environments forward backward x.
 eapply (telescope_checked_source_selected_equation nb kinds T base w env u encode Matches ctor_tag result_ok
   Γ sorts Valid local_typing Q n i); try eassumption.
 intros c bound matches.
 eapply generic_plain_rec_args_strong; [exact (independent c bound matches)|].
 exact (positive c bound matches).
Qed.
End SelectedStep.

Section CanonicalChildren.
Context {cf : checker_flags} (Σ : global_env_ext)
 (kn : kername) (md : mutual_inductive_body) (g0 : genv) (R : vfam).
Let bounded := telescope_bounded_candidate md R.
Context
 (hsnd : forall Γ t A, typing Σ Γ t A -> Pty Σ (gV g0 kn md bounded) Γ t A)
 (hconv : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ (gV g0 kn md bounded) Γ  t u A)
 (informative : forall ind declaration body, declared_inductive Σ ind declaration body ->
   ind.(inductive_mind) = kn -> Sort.is_propositional body.(ind_sort) = false).

(** Canonical child indices discharge both correspondence directions. *)
Theorem telescope_checked_canonical_source_equation
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type)
 nb kinds T base w env u Matches ctor_tag result_ok
 (Γ : nat -> context) (sorts : nat -> list sort) (contexts : nat -> nat -> context)
 (Valid : nat -> ZFSet -> SProp)
 (local_typing : forall n i c, Valid n i -> c < kinds -> Matches i c ->
   tallD (base i) (w i) (QTf kn (base i) (w i) n nb u
     (fun j args => Valid n (telescope_child_index j args))) (T c) (env i))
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
   telescope_selected_operator kn kinds T base w env telescope_child_index Matches ctor_tag result_ok
     (telescope_encoded_children md (w i) R) (i,x).
Proof.
 intros count valid constants agreement independent positive lets checked hv environments x.
 eapply telescope_checked_generic_source_equation; try eassumption.
 - intros j args a. apply telescope_encoded_children_forward.
 - intros j args a. apply telescope_encoded_children_backward.
Qed.
End CanonicalChildren.
End ModelNestedTypedReconstruction.

(* ---- run 212: merged from ModelNestedObservedChildren.v ---- *)
Module ModelNestedObservedChildren.
(** Recursive child reconstruction through noninjective observations. Family
    tags are retained because the universe bound may differ between families;
    raw arguments need not be recoverable from an observed index. *)
Import Stdlib.ssr.ssreflect.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.Typing.PCUICWeakeningEnvTyp.
Import MetaRocq.SetModel.SetLogic MetaRocq.SetModel.SetTheory MetaRocq.SetModel.Nested.NestedFixedPoint MetaRocq.SetModel.Nested.NestedGenericPositivity MetaRocq.SetModel.SupportedSpec.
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
 (hconv : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ (gV g0 kn md bounded) Γ  t u A)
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
End ModelNestedObservedChildren.
