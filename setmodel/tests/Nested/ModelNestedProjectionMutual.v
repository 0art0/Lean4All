(* Distributed under the terms of the MIT license. *)
(** Connect the observed recursive construction to the actual source record
    and dependent-family metadata of the primitive-projection regression. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import GuardInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInterp NestedFixedPoint
 NestedMutualDeclarations NestedGenericMaterialCapturesTests ModelNestedObservedCapture.
Import MetaRocq.SetModel.Nested.NestedGenericMaterialCapturesTests.ModelNestedProjectionCaptureTests.
Module ModelNestedProjectionMutual (Import Z : IZFU).
Module P := ModelNestedProjectionCaptureTests.ModelNestedProjectionCaptureTests Z.
Module R := ModelNestedObservedCapture.ModelNestedObservedCapture Z.
Import P.M P.M.L.
Set Default Goal Selector "!".
Lemma capsule_source_values g v T c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [T] ↔
 (∃ A ∈ 𝕍 0, (∃ t ∈ T, c ≡ R.capture_record A t)).
Proof.
 split.
 - intro member.
   pose proof (ind_sem_elim g ngp_capsule_block ngp_capsule_record [] v [T] [] c eq_refl member)
     as[k[bs[value fit]]].
   unfold ctor_fits in fit.
   destruct k as[|k]; [cbn in fit|destruct k; cbn in fit; destruct fit].
   destruct bs as[|A[|t[|extra rest]]].
   + destruct (eqS_S_0 _ (sym (fstS fit))).
   + destruct (eqS_S_0 _ (sym (fequal Nat.pred (fstS fit)))).
   + exists A. split; [exact (fstS (fstS (sndS fit)))|].
     exists t. split; [exact (fstS (sndS (fstS (sndS fit))))|exact value].
   + destruct (eqS_S_0 _ (fequal (fun n => Nat.pred (Nat.pred n)) (fstS fit))).
 - intros[A[small[t[ht value]]]].
   assert (fit : ctor_fits g (subst_instance_valuation [] v)
      ngp_capsule_block ngp_capsule_record [T] [] 0 [A;t]).
   { split; [reflexivity|]. split; [split; [exact small|split; [exact ht|exact ttS]]|reflexivity]. }
   pose proof (ind_sem_intro g ngp_capsule_block ngp_capsule_record 0 [] v [T] [] [A;t] eq_refl fit) as member.
   exact (transpS (fun x => x ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [T]) (sym value) member).
Qed.
Lemma capsule_source_valuation g v w T c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [T] ->
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] w [T].
Proof. intro h. exact (sndS (capsule_source_values g w T c) (fstS (capsule_source_values g v T c) h)). Qed.
Lemma family_source_valuation g v w T c f :
 f ∈ ind_sem g ngp_family_block ngp_family_body [] v [T;c] ->
 f ∈ ind_sem g ngp_family_block ngp_family_body [] w [T;c].
Proof. intro h. exact (sndS (P.family_exact_values g w T c f) (fstS (P.family_exact_values g v T c f) h)). Qed.
Lemma projection_family_capsule : (mkInd ngp_family 0 == mkInd ngp_capsule 0) = false.
Proof. vm_compute. reflexivity. Qed.
Lemma projection_outer_tree : (mkInd ngp_outer 0 == mkInd ngp_tree 0) = false.
Proof. vm_compute. reflexivity. Qed.
Definition projection_outer_body := nested_declaration_body ngp_outer [] 1 [ngp_parameter] 0 (ngp_view "outer" ngp_sort ngp_outer_constructor).
Definition projection_tree_body := nested_declaration_body ngp_tree [] 1 [] 0 ngp_tree_view.
(** Only the type interpretation is changed here. Constructor and case
    interpretation are not being claimed for a completed global environment. *)
Definition projection_prefix (g : genv) : genv :=
 mk_genv g.(g_const)
  (fun ind u v args =>
    if ind == mkInd ngp_capsule 0 then ind_sem g ngp_capsule_block ngp_capsule_record u v args
    else if ind == mkInd ngp_family 0 then ind_sem g ngp_family_block ngp_family_body u v args
    else g.(g_ind) ind u v args)
  g.(g_ctor) g.(g_branch).
Lemma projection_outer_values g v T y :
 y ∈ ind_sem (projection_prefix g) ngp_outer_block projection_outer_body [] v [T] ↔
 (∃ c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [T],
   (∃ f ∈ ind_sem g ngp_family_block ngp_family_body [] v [T;c], y ≡ R.capture_outer c f)).
Proof.
 split.
 - intro member.
   pose proof (ind_sem_elim (projection_prefix g) ngp_outer_block projection_outer_body [] v [T] [] y eq_refl member)
     as[k[bs[value fit]]].
   unfold ctor_fits in fit.
   destruct k as[|k]; [cbn in fit; rw ?eqb_refl ?projection_family_capsule in fit|destruct k; cbn in fit; destruct fit].
   destruct bs as[|c[|f[|extra rest]]].
   + destruct (eqS_S_0 _ (sym (fstS fit))).
   + destruct (eqS_S_0 _ (sym (fequal Nat.pred (fstS fit)))).
   + exists c. split; [exact (capsule_source_valuation g _ v T c (fstS (fstS (sndS fit))))|].
     exists f. split; [exact (family_source_valuation g _ v T c f (fstS (sndS (fstS (sndS fit)))))|exact value].
   + destruct (eqS_S_0 _ (fequal (fun n => Nat.pred (Nat.pred n)) (fstS fit))).
 - intros[c[hc[f[hf value]]]].
   assert (fit : ctor_fits (projection_prefix g) (subst_instance_valuation [] v)
      ngp_outer_block projection_outer_body [T] [] 0 [c;f]).
   { cbn. rw ?eqb_refl ?projection_family_capsule.
     split; [reflexivity|]. split; [|reflexivity]. split.
     - exact (capsule_source_valuation g v _ T c hc).
     - split; [exact (family_source_valuation g v _ T c f hf)|exact ttS]. }
   pose proof (ind_sem_intro (projection_prefix g) ngp_outer_block projection_outer_body 0 [] v [T] [] [c;f] eq_refl fit) as member.
   exact (transpS (fun x => x ∈ ind_sem (projection_prefix g) ngp_outer_block projection_outer_body [] v [T]) (sym value) member).
Qed.
Lemma projection_outer_valuation g v w T o :
 o ∈ ind_sem (projection_prefix g) ngp_outer_block projection_outer_body [] v [T] ->
 o ∈ ind_sem (projection_prefix g) ngp_outer_block projection_outer_body [] w [T].
Proof.
 intro h. destruct (fstS (projection_outer_values g v T o) h) as[c[hc[f[hf value]]]].
 apply (sndS (projection_outer_values g w T o)). exists c. split; [exact (capsule_source_valuation g v w T c hc)|].
 exists f. split; [exact (family_source_valuation g v w T c f hf)|exact value].
Qed.
Definition projection_tree_environment (g : genv) (T : ZFSet) : genv :=
 mk_genv g.(g_const)
  (fun ind u v args =>
    if ind == mkInd ngp_tree 0 then T
    else if ind == mkInd ngp_outer 0 then ind_sem (projection_prefix g) ngp_outer_block projection_outer_body u v args
    else (projection_prefix g).(g_ind) ind u v args)
  g.(g_ctor) g.(g_branch).
Lemma projection_tree_values g v T x :
 x ∈ ind_sem (projection_tree_environment g T) ngp_tree_block projection_tree_body [] v [] ↔
 (x ≡ R.capture_leaf ∨
  (∃ o ∈ ind_sem (projection_prefix g) ngp_outer_block projection_outer_body [] v [T], x ≡ ⟨tag 1;enc [o]⟩)).
Proof.
 split.
 - intro member.
   pose proof (ind_sem_elim (projection_tree_environment g T) ngp_tree_block projection_tree_body [] v [] [] x eq_refl member)
     as[k[bs[value fit]]].
   unfold ctor_fits in fit. destruct k as[|[|k]].
   + cbn in fit. rw ?eqb_refl ?projection_outer_tree in fit. destruct bs as[|a bs].
     * left. exact value.
     * destruct (eqS_S_0 _ (fstS fit)).
   + cbn in fit. rw ?eqb_refl ?projection_outer_tree in fit. destruct bs as[|o[|extra rest]].
     * destruct (eqS_S_0 _ (sym (fstS fit))).
     * right. exists o. split; [exact (projection_outer_valuation g _ v T o (fstS (fstS (sndS fit))))|exact value].
     * destruct (eqS_S_0 _ (fequal Nat.pred (fstS fit))).
   + destruct k; cbn in fit; destruct fit.
 - intros[value|[o[ho value]]].
   + refine (transpS (fun x => x ∈ ind_sem (projection_tree_environment g T) ngp_tree_block projection_tree_body [] v []) (sym value) _).
     apply (ind_sem_intro (projection_tree_environment g T) ngp_tree_block projection_tree_body 0 [] v [] [] [] eq_refl).
     split; [reflexivity|]. split; [exact ttS|reflexivity].
   + refine (transpS (fun x => x ∈ ind_sem (projection_tree_environment g T) ngp_tree_block projection_tree_body [] v []) (sym value) _).
     apply (ind_sem_intro (projection_tree_environment g T) ngp_tree_block projection_tree_body 1 [] v [] [] [o] eq_refl).
     cbn. rw ?eqb_refl ?projection_outer_tree. split; [reflexivity|]. split; [split; [exact (projection_outer_valuation g v _ T o ho)|exact ttS]|reflexivity].
Qed.
Definition projection_source_step g v T x : SProp :=
 x ≡ R.capture_leaf ∨
 (∃ c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [T],
  (∃ f ∈ ind_sem g ngp_family_block ngp_family_body [] v [T;c], x ≡ R.capture_node c f)).
Theorem projection_source_operator g v T x :
 nested_operator (R.capture_main_step 0) (R.capture_source_step 0) (fun t => t ∈ T) x ↔
 projection_source_step g v T x.
Proof.
 split.
 - intros[leaf|[A[small[t[ht[f[hf value]]]]]]]; [now left|].
   right. exists (R.capture_record A t). split.
   + apply (sndS (capsule_source_values g v T _)). exists A. split; [exact small|].
     exists t. split; [exact ht|reflexivity].
   + exists f. split; [|exact value].
     apply (sndS (P.family_exact_values g v T _ f)).
     exact (sndS (fstS (R.capture_container_values 0 _ _ _) hf)).
 - intros[leaf|[c[hc[f[hf value]]]]]; [now left|].
   destruct (fstS (capsule_source_values g v T c) hc) as[A[small[t[ht same]]]].
   right. exists A. split; [exact small|]. exists t. split; [exact ht|]. exists f. split.
   + apply (sndS (R.capture_container_values 0 _ _ _)). split.
     * exact (transpS (fun A => A ∈ 𝕍 0) (sym (R.capture_code_record A t)) small).
     * pose proof (fstS (P.family_exact_values g v T c f) hf) as fields.
       exact (transpS (fun c => ∃ a ∈ R.capture_code c, f ≡ R.capture_family a) same fields).
   + exact (trans value (fequal (fun c => R.capture_node c f) same)).
Qed.
Theorem projection_source_set_model g v : exS ZFSet (fun Trees =>
 Trees ∈ 𝕍 1 ∧
 (forall x, x ∈ Trees ↔ projection_source_step g v Trees x) ∧
 (forall x, x ∈ Trees ↔ R.capture_mutual 0 x) ∧
 (forall c, c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [Trees] ->
  ind_sem g ngp_family_block ngp_family_body [] v [Trees;c] ≡ R.O.observed_family 0 (R.capture_code c))).
Proof.
 destruct (R.capture_set_model 0) as[Trees[small[members[mutuals[containers fibres]]]]].
 pose proof (nested_operator_mono _ _ (R.capture_main_mono 0) (R.capture_source_mono 0)) as mono.
 exists Trees. split; [exact small|]. split.
 - intro x. split; intro h.
   + apply (fstS (projection_source_operator g v Trees x)).
     refine (mono _ _ (fun x hx => sndS (members x) hx) x _).
     exact (nested_lfp_unfold _ mono x (fstS (members x) h)).
   + apply (sndS (members x)). apply (nested_lfp_closed _ mono).
     refine (mono _ _ (fun x hx => fstS (members x) hx) x _).
     exact (sndS (projection_source_operator g v Trees x) h).
 - split; [exact mutuals|]. intros c hc. exact (P.observed_fibre_realizes_source g v Trees c hc).
Qed.
(** The induction hypothesis concerns the recursive payload of the original
    record. The source record itself is never pruned or hoisted. *)
Theorem projection_source_induction g v Trees
 (members : forall x, x ∈ Trees ↔ R.capture_source 0 x)
 (P : ZFSet -> SProp) (leaf : P R.capture_leaf)
 (node : forall c f,
   c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [Trees] ->
   f ∈ ind_sem g ngp_family_block ngp_family_body [] v [Trees;c] ->
   P (R.capture_payload c) -> P (R.capture_node c f)) :
 forall x, x ∈ Trees -> P x.
Proof.
 intros x hx. apply (R.capture_source_induction 0 P leaf); [|exact (fstS (members x) hx)].
 intros A t f small ht pt hf. apply node.
 - apply (sndS (capsule_source_values g v Trees _)). exists A. split; [exact small|].
   exists t. split; [exact (sndS (members t) ht)|reflexivity].
 - apply (sndS (P.family_exact_values g v Trees _ f)).
   pose proof (sndS (fstS (R.O.observed_family_values 0 A f) hf)) as fields.
   exact (transpS (fun A => ∃ a ∈ A, f ≡ R.capture_family a)
     (sym (R.capture_code_record A t)) fields).
 - exact (transpS P (sym (R.capture_payload_record A t)) pt).
Qed.
Theorem projection_metadata_operator g v T x :
 x ∈ ind_sem (projection_tree_environment g T) ngp_tree_block projection_tree_body [] v [] ↔
 projection_source_step g v T x.
Proof.
 split; intro h.
 - destruct (fstS (projection_tree_values g v T x) h) as[leaf|[o[ho value]]]; [now left|].
   destruct (fstS (projection_outer_values g v T o) ho) as[c[hc[f[hf outer]]]].
   right. exists c. split; [exact hc|]. exists f. split; [exact hf|].
   exact (trans value (fequal (fun o => ⟨tag 1;enc [o]⟩) outer)).
 - apply (sndS (projection_tree_values g v T x)).
   destruct h as[leaf|[c[hc[f[hf value]]]]]; [now left|].
   right. exists (R.capture_outer c f). split; [|exact value].
   apply (sndS (projection_outer_values g v T _)). exists c. split; [exact hc|].
   exists f. split; [exact hf|reflexivity].
Qed.
(** A fixed point of the original constructor denotation, and the same
    values as the observed-index mutual construction. *)
Theorem projection_metadata_set_model g v : exS ZFSet (fun Trees =>
 Trees ∈ 𝕍 1 ∧
 Trees ≡ ind_sem (projection_tree_environment g Trees) ngp_tree_block projection_tree_body [] v [] ∧
 (forall x, x ∈ Trees ↔ R.capture_mutual 0 x)).
Proof.
 destruct (projection_source_set_model g v) as[Trees[small[equation[mutuals copies]]]].
 exists Trees. split; [exact small|]. split; [|exact mutuals].
 apply ZFext; intros x h.
 - exact (sndS (projection_metadata_operator g v Trees x) (fstS (equation x) h)).
 - exact (sndS (equation x) (fstS (projection_metadata_operator g v Trees x) h)).
Qed.
End ModelNestedProjectionMutual.
