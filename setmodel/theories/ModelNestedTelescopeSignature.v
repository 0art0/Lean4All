(* Distributed under the terms of the MIT license. *)
(** Extract finite constructor signatures from PCUIC field telescopes. Captured
    parameters live in the family assignment, outside the encoded fields.
    The unfiltered signature supplies a bound; a result predicate retains
    index constraints. Shape and semantic local-typing premises are explicit: arbitrary emitted
    candidates do not automatically satisfy them. *)
From Stdlib Require Import ssreflect.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 ModelRelBlock ModelNestedStratified NestedGenericPositivity NestedGenericExpansion
 NestedGenericMaterialReduction SupportedSpec SupportedPositivity.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
Module ModelNestedTelescopeSignature (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRelBlock.ModelRelBlock Z C.
Module F := ModelNestedStratified.ModelNestedStratified Z.
Import L.
Set Default Goal Selector "!".

(** Upstream positivity reduction may unfold lets on an accepted spine
    (see [ModelRecursive.positivity_step_shape]); such steps keep the
    owner occurrence and the syntactic positivity shape. *)
Lemma generic_step_pos_shape {cf : checker_flags} kn nb u0 Σ Γ t u :
 positivity_step Σ Γ t u -> prod_ind_shape kn t -> no_ind_occ kn t = false ->
 (prod_ind_shape kn u × no_ind_occ kn u = false) × (pos_shape kn nb u0 u -> pos_shape kn nb u0 t).
Proof.
 destruct 1; intros shape absent; cbn in shape; try discriminate;
   try solve [rw prod_ind_shape_mkApps_fix in shape; discriminate].
 lazymatch goal with |- (is_true (prod_ind_shape _ (subst1 ?b 0 ?B)) × _) × _ =>
   cbn in absent |- *;
   apply andb_prop in shape as [shape body]; apply andb_prop in shape as [value domain];
   rw value domain in absent |- *; cbn in absent |- *;
   split; [split|]
 end.
 - apply prod_ind_shape_subst; [cbn; now rw value|exact body].
 - lazymatch goal with |- no_ind_occ _ ?r = false =>
     destruct (no_ind_occ kn r) eqn:occurs; [|reflexivity] end.
   rw (no_ind_occ_subst_rev _ _ _ _ occurs) in absent. discriminate absent.
 - intros positive. exact (pos_shape_subst kn _ _ _ 0 _ (prod_ind_pshape _ _ body) positive).
Qed.

Lemma generic_reduction_pos_shape {cf : checker_flags} kn nb u0 Σ Γ t u :
 positivity_reduction Σ Γ t u -> prod_ind_shape kn t -> no_ind_occ kn t = false ->
 (prod_ind_shape kn u × no_ind_occ kn u = false) × (pos_shape kn nb u0 u -> pos_shape kn nb u0 t).
Proof.
 induction 1 as [t|t u v step rest IH]; intros shape absent.
 - split; [split; assumption|trivial].
 - destruct (generic_step_pos_shape kn nb u0 Σ Γ t u step shape absent) as [[hu au] back].
   destruct (IH hu au) as [hv back']. split; [exact hv|].
   intros positive. exact (back (back' positive)).
Qed.

(** Generic positivity fixes the exact recursive head, universe instance and
    owner-free indices whenever a field has the model's product shape. *)
Lemma generic_plain_pos_shape {cf : checker_flags} {gc : GuardChecker} abstracts {Σ kn md Γ t} :
 generic_positive_argument_using abstracts Σ kn md [] Γ t ->
 no_ind_occ kn t = false -> prod_ind_shape kn t ->
 pos_shape kn #|md.(ind_bodies)| (abstract_ind_instance md) t.
Proof.
 revert Γ t. fix IH 3. intros Γ t positive absent shape.
 depelim positive.
 - unfold no_block_occ in i. rtoProp. congruence.
 - cbn. destruct m as [owner found].
   assert (bound : inductive_ind ind < #|ind_bodies md|) by exact (nth_error_Some_length found).
   rw owner eqb_refl (proj2 (Nat.ltb_lt _ _) bound) eqb_refl /=.
   apply All_forallb. eapply All_impl; [exact a|]. intros x hx. unfold no_block_occ in hx. now rtoProp.
 - assert (free : no_ind_occ kn A) by (unfold no_block_occ in i; now rtoProp).
   cbn in absent, shape |- *. rw free in absent |- *. cbn in absent |- *. exact (IH _ _ positive absent shape).
 - (* [prod_ind_shape] now admits harmless lets (upstream SupportedSpec). *)
   lazymatch goal with |- is_true (pos_shape _ _ _ (tLetIn _ _ ?b ?A ?B _)) =>
     cbn in absent, shape |- *;
     apply andb_prop in shape as [shape body]; apply andb_prop in shape as [value domain];
     rw value domain in absent |- *; cbn in absent |- *;
     apply (pos_shape_subst kn _ _ [b] 0 B (prod_ind_pshape _ _ body));
     apply (IH _ _ positive);
     [destruct (no_ind_occ kn (subst [b] 0 B)) eqn:occurs; [|reflexivity];
      rw (no_ind_occ_subst_rev _ _ _ _ occurs) in absent; discriminate absent
     |apply prod_ind_shape_subst; [cbn; now rw value|exact body]]
   end.
 - change (positivity_reduction Σ Γ t reduct) in p. destruct p as [t0|t0 u0 v0 step rest].
   + exact (IH _ _ positive absent shape).
   + destruct (generic_reduction_pos_shape kn #|md.(ind_bodies)| (abstract_ind_instance md) Σ Γ _ _
       (pos_red_step _ _ _ _ _ step rest) shape absent) as [[shape' absent'] back].
     exact (back (IH _ _ positive absent' shape')).
 - contradiction.
 - cbn in shape. apply eqb_eq in shape. contradiction.
 - (* [gpa_up]: [prod_ind_shape] excludes lifts. *)
   cbn in shape. discriminate shape.
 - (* [gpa_upA]: [prod_ind_shape] excludes lifts. *)
   cbn in shape. discriminate shape.
Qed.

(** The same shape follows directly for a field produced by the certified
    expansion, using the materialized field that the compiler records. *)
Lemma generic_material_plain_pos_shape {cf : checker_flags} {gc : GuardChecker}
 abstracts {Σ kn md Γ source field} :
 generic_field_expansion_using abstracts Σ kn md [] Γ source field ->
 no_ind_occ kn (material_field_term kn (abstract_ind_instance md) field) = false ->
 prod_ind_shape kn (material_field_term kn (abstract_ind_instance md) field) ->
 pos_shape kn #|md.(ind_bodies)| (abstract_ind_instance md)
   (material_field_term kn (abstract_ind_instance md) field).
Proof.
 intros expanded recursive shape.
 apply (generic_plain_pos_shape abstracts (generic_material_field_positive Σ kn md abstracts _ _ _ _ expanded)); assumption.
Qed.

Lemma generic_plain_rec_args_strong {cf : checker_flags} {gc : GuardChecker}
 abstracts Σ kn md (contexts : nat -> context) recs T :
 rec_args_ok kn recs T ->
 (forall q d, nth_error T q = Some d -> d.(decl_body) = None ->
   no_ind_occ kn d.(decl_type) = false ->
   prod_ind_shape kn d.(decl_type) *
   generic_positive_argument_using abstracts Σ kn md [] (contexts q) d.(decl_type))%type ->
 rec_args_strong kn md recs T.
Proof.
 intros independent fields. apply rec_args_strong_of; [exact independent|].
 intros q d found assumption recursive.
 destruct (fields q d found assumption recursive) as [shape positive].
 exact (generic_plain_pos_shape abstracts positive recursive shape).
Qed.

(** Restricting data to an admissible constructor must not require bounding
    inadmissible telescopes. This uses a small guarded singleton as the union
    index, without deciding the guard or choosing a set. *)
Lemma nested_guarded_small n (guard : SProp) A :
 (guard -> A ∈ 𝕍 n) -> ZFcomp A (fun _ => guard) ∈ 𝕍 n.
Proof.
 intro small. pose (D := ZFcomp (setSingl ∅) (fun _ => guard)).
 assert (equal : ZFcomp A (fun _ => guard) ≡ ⋃ (repl D (fun _ => A))).
 { apply ZFext; intros x hx.
   - apply ZFincomp in hx. destruct hx as [ha hg]. apply ZFinunion. exists A. split; [|exact ha].
     apply in_repl. exists ∅. split; [apply ZFincomp; split; [apply inSetSingl; reflexivity|exact hg]|reflexivity].
   - apply ZFinunion in hx. destruct hx as [B [hb hx]]. apply in_repl in hb.
     destruct hb as [d [hd equal]]. apply ZFincomp in hd. apply ZFincomp. split.
     + exact (transpS (fun X => x ∈ X) equal hx).
     + exact (sndS hd). }
 refine (transpS (fun X => X ∈ 𝕍 n) (sym equal) _).
 apply union_repl_in_univ; [apply comp_in_univ, setSingl_sorting, empty_in_univ|].
 intros d hd. apply small. apply ZFincomp in hd. exact (sndS hd).
Qed.
(** The local semantic premise comes from checked constructor-field sorts,
    using the soundness induction hypothesis for the arities environment. *)
Section CheckedFields.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv)
 (hsnd : forall Γ t A, typing Σ Γ t A -> Pty Σ g Γ t A)
 (hconv : forall Γ  t u A, convSpec0 typing Σ Γ  t u A -> Pcm Σ g Γ  t u A).
Theorem telescope_checked_local_typing kn nb n u0 (Fit : valuation -> nat -> list ZFSet -> SProp)
 (bottom : forall v E ind instance args, inductive_mind ind = kn -> inductive_ind ind < nb ->
   ∅ ∈ interp g v E (tInd ind instance args))
 (fit : forall Γ ind args A v E, inductive_mind ind = kn -> typing Σ Γ (tInd ind u0 args) A ->
   satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
   (forall X, X ∈ interp g v E A -> X ∈ 𝕍 n) -> Fit v (inductive_ind ind) (map (interp g v E) args))
 Γ Δ sorts v E :
 sorts_local_ctx (lift_typing typing) Σ Γ Δ sorts -> satisfies v (global_ext_constraints Σ) ->
 (forall s, In s sorts -> interp_sort v s ⊂ 𝕍 n) -> sat_ctx g v E Γ ->
 tallD g v (QTf kn g v n nb u0 (Fit v)) (List.rev Δ) E.
Proof.
 intros checked hv bounds context.
 refine (sorts_ctx_tallD Σ g hsnd (QTf kn g v n nb u0 (Fit v)) Γ Δ sorts checked v hv _ E context).
 intros Γ' t s typed present assignment satisfied.
 assert (small_sort : forall X, X ∈ interp g v assignment (tSort s) -> X ∈ 𝕍 n).
 { exact (bounds s present). }
 destruct (hsnd _ _ _ typed) as [_ [membership]].
 assert (canonical : rtype kn nb t ->
   cur g v t assignment (fun _ => ∅) ∈ interp g v assignment t ∧ dsmall g v n t assignment ∧
   (pos_shape kn nb u0 t -> ∀ e ∈ dset g v t assignment,
     Fit v (concl_ind t) (map (interp g v (denv g v t assignment e)) (dargs t)))).
 { intro recursive. destruct (canon_typed' Σ g hsnd hconv kn nb n u0 Fit bottom fit t Γ' (tSort s) recursive typed)
     as [ready]. exact (ready v assignment hv satisfied small_sort). }
 split.
 - split; [exact (small_sort _ (membership v assignment hv satisfied))|].
   intro recursive. split; [exact (fstS (canonical recursive))|exact (fstS (sndS (canonical recursive)))].
 - intro shape. exact (sndS (sndS (canonical (pos_shape_rtype _ _ _ _ shape))) shape).
Qed.
End CheckedFields.

Section Signature.
Context (kn : kername) (nb kinds : nat) (T : nat -> list context_decl)
 (g : ZFSet -> genv) (w : ZFSet -> valuation) (env : ZFSet -> nat -> ZFSet)
 (u : Instance.t) (encode : nat -> list ZFSet -> ZFSet)
 (Matches : ZFSet -> nat -> SProp) (ctor_tag : nat -> nat).
Definition telescope_positions := fold_right Nat.max 0 (map (fun c => #|T c|) (seq 0 kinds)).
Lemma telescope_position_bound c : c < kinds -> #|T c| <= telescope_positions.
Proof.
 intro hc. assert (present : In c (seq 0 kinds)) by (apply in_seq; lia).
 unfold telescope_positions. revert present. generalize (seq 0 kinds).
 intros l. induction l as [|d l IH]; cbn; [intros []|].
 intros [->|h]; [lia|]. specialize (IH h). lia.
Qed.
Definition telescope_data i c := ZFcomp (tset (g i) (w i) (T c) (env i)) (fun _ => Matches i c).
Definition telescope_fields c nr := dec (context_assumptions (T c)) nr.
Definition telescope_domain i c p nr := domw kn (g i) (w i) (T c) (env i) (telescope_fields c nr) 0 p.
Definition telescope_child i c p nr d := encode (cbw (T c) 0 p)
 (cargw kn (g i) (w i) (T c) (env i) (telescope_fields c nr) 0 p d).
Definition telescope_value i c nr h := ⟨tag (ctor_tag c);
 enc (merge kn (g i) (w i) (T c) (env i) (telescope_fields c nr) h 0)⟩.
Lemma telescope_data_decoded i c nr : nr ∈ telescope_data i c ->
 Matches i c ∧ nr ≡ enc (telescope_fields c nr) ∧
 tsat (g i) (w i) (T c) (env i) (telescope_fields c nr).
Proof.
 intro present. apply ZFincomp in present. destruct present as [data matches].
 apply in_tset in data. destruct data as [bs [equal [count typed]]].
 apply (eqS_nat_elim _ _ _ count). intro count'.
 assert (decoded : telescope_fields c nr ≡ bs).
 { unfold telescope_fields. refine (trans (fequal _ equal) _). rw -count'. apply dec_enc. }
 split; [exact matches|]. split.
 - exact (trans equal (sym (fequal enc decoded))).
 - exact (transpS (fun l => tsat (g i) (w i) (T c) (env i) l) (sym decoded) typed).
Qed.
(** A constructor's result indices can depend on its actual fields. They
    belong in this predicate, not in the recursive-domain approximation. *)
Definition telescope_selected_operator (result_ok : ZFSet -> nat -> list ZFSet -> SProp)
 (Q : nested_pred (ZFSet * ZFSet)) : nested_pred (ZFSet * ZFSet) :=
 fun ix => exS nat (fun c => ltS c kinds ∧ (∃ nr ∈ telescope_data ix.1 c,
 exS (nat -> ZFSet -> ZFSet) (fun h =>
 (forall p d, p < telescope_positions -> d ∈ telescope_domain ix.1 c p nr ->
   Q (telescope_child ix.1 c p nr d,h p d)) ∧
 result_ok ix.1 c (merge kn (g ix.1) (w ix.1) (T c) (env ix.1) (telescope_fields c nr) h 0) ∧
 ix.2 ≡ telescope_value ix.1 c nr h))).
Lemma telescope_selected_mono result_ok : nested_mono (telescope_selected_operator result_ok).
Proof.
 intros Q Q' included [i x] [c [hc [nr [hnr [h [children [result value]]]]]]].
 exists c. split; [exact hc|]. exists nr. split; [exact hnr|]. exists h. split.
 - intros p d hp hd. exact (included _ (children _ _ hp hd)).
 - split; assumption.
Qed.
Lemma telescope_selected_bound result_ok Q : nested_le (telescope_selected_operator result_ok Q)
 (F.nested_fibre_operator kinds telescope_positions telescope_data telescope_domain telescope_child telescope_value (fun _ => TrueS) Q).
Proof.
 intros [i x] [c [hc [nr [hnr [h [children [_ value]]]]]]].
 split; [exact ttS|]. exists c. split; [exact hc|]. exists nr. split; [exact hnr|].
 exists h. split; assumption.
Qed.
Context (Valid : nat -> ZFSet -> SProp)
 (shapes : forall c, c < kinds -> ptypes kn nb u (T c))
 (local_typing : forall n i c, Valid n i -> c < kinds -> Matches i c ->
   tallD (g i) (w i) (QTf kn (g i) (w i) n nb u (fun j args => Valid n (encode j args))) (T c) (env i))
 (bottom : forall i v E ind instance args x, inductive_mind ind = kn ->
   x ∈ interp (g i) v E (tInd ind instance args) -> x ≡ ∅)
 (tag_injective : forall i c c', c < kinds -> c' < kinds -> Matches i c -> Matches i c' ->
   ctor_tag c ≡ ctor_tag c' -> c ≡ c').
Lemma telescope_local_QT n i c : Valid n i -> c < kinds -> Matches i c ->
 tallD (g i) (w i) (QT kn (g i) (w i) n nb) (T c) (env i).
Proof.
 intros hi hc hm. refine (tallD_impl _ _ _ _ _ _ _ (local_typing n i c hi hc hm)).
 intros t E ht. exact (fstS ht).
Qed.
Lemma telescope_data_small n i c : Valid n i -> c < kinds -> telescope_data i c ∈ 𝕍 n.
Proof.
 intros hi hc. apply nested_guarded_small. intro hm. apply tset_in_univ.
 refine (tallD_tsmall _ _ n (QT kn (g i) (w i) n nb) _ _ _ (telescope_local_QT n i c hi hc hm)).
 intros t E ht. exact (fstS ht).
Qed.
Lemma telescope_domain_small n i c p nr : Valid n i -> c < kinds -> p < telescope_positions ->
 nr ∈ telescope_data i c -> telescope_domain i c p nr ∈ 𝕍 n.
Proof.
 intros hi hc hp hnr. destruct (telescope_data_decoded i c nr hnr) as [hm [_ hs]].
 exact (domw_small kn (g i) (w i) n nb _ _ _ _ _ (ptypes_rtypes _ _ _ _ (shapes c hc))
   (telescope_local_QT n i c hi hc hm) hs).
Qed.
Lemma telescope_child_valid n i c p nr d : Valid n i -> c < kinds -> p < telescope_positions ->
 nr ∈ telescope_data i c -> d ∈ telescope_domain i c p nr -> Valid n (telescope_child i c p nr d).
Proof.
 intros hi hc hp hnr hd. destruct (telescope_data_decoded i c nr hnr) as [hm [_ hs]].
 exact (cargw_fit kn (g i) (w i) n nb u (fun j args => Valid n (encode j args))
   _ _ _ _ _ _ (shapes c hc) (local_typing n i c hi hc hm) hs hd).
Qed.
Lemma telescope_value_ext n i c nr h h' : Valid n i -> c < kinds -> nr ∈ telescope_data i c ->
 (forall p d, p < telescope_positions -> d ∈ telescope_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < telescope_positions -> d ∈ telescope_domain i c p nr -> h p d ≡ h' p d) ->
 telescope_value i c nr h ≡ telescope_value i c nr h'.
Proof.
 intros hi hc hnr small equal. unfold telescope_value. apply fequal, fequal, merge_ext.
 intros p d hd. apply equal; [|exact hd].
 pose proof (domw_bound kn (g i) (w i) (T c) (env i) (telescope_fields c nr) 0 p d hd).
 pose proof (telescope_position_bound c hc). lia.
Qed.
Lemma telescope_value_small n i c nr h : Valid n i -> c < kinds -> nr ∈ telescope_data i c ->
 (forall p d, p < telescope_positions -> d ∈ telescope_domain i c p nr -> h p d ∈ 𝕍 n) ->
 telescope_value i c nr h ∈ 𝕍 n.
Proof.
 intros hi hc hnr children. destruct (telescope_data_decoded i c nr hnr) as [hm [_ hs]].
 unfold telescope_value. apply setMkPair_sorting; [apply tag_in_univ|]. apply enc_in_univ.
 apply (merge_small kn (g i) (w i) n nb _ _ _ _ _ (ptypes_rtypes _ _ _ _ (shapes c hc))
   (telescope_local_QT n i c hi hc hm) hs).
 intros p d hd. apply children; [|exact hd].
 pose proof (domw_bound kn (g i) (w i) (T c) (env i) (telescope_fields c nr) 0 p d hd).
 pose proof (telescope_position_bound c hc). lia.
Qed.
Lemma telescope_value_inj n i c c' nr nr' h h' : Valid n i -> c < kinds -> c' < kinds ->
 nr ∈ telescope_data i c -> nr' ∈ telescope_data i c' ->
 (forall p d, p < telescope_positions -> d ∈ telescope_domain i c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < telescope_positions -> d ∈ telescope_domain i c' p nr' -> h' p d ∈ 𝕍 n) ->
 telescope_value i c nr h ≡ telescope_value i c' nr' h' -> c ≡ c' ∧ nr ≡ nr' ∧
 (forall p d, p < telescope_positions -> d ∈ telescope_domain i c p nr -> h p d ≡ h' p d).
Proof.
 intros hi hc hc' hnr hnr' small small' equal.
 destruct (telescope_data_decoded i c nr hnr) as [hm [encoded typed]].
 destruct (telescope_data_decoded i c' nr' hnr') as [hm' [encoded' typed']].
 destruct (pair_inj _ _ _ _ equal) as [tags fields].
 have same := tag_injective i c c' hc hc' hm hm' (tag_inj _ _ tags). destruct same.
 have merged := enc_inj _ _ (eq_trans (merge_length _ _ _ _ _ _ _ _) (eq_sym (merge_length _ _ _ _ _ _ _ _))) fields.
 destruct (merge_inj kn (g i) (w i) (bottom i) nb (T c) (env i)
   (telescope_fields c nr) (telescope_fields c nr') h h' 0
   (ptypes_rtypes _ _ _ _ (shapes c hc)) typed typed' (dec_length _ _) (dec_length _ _) merged) as [data children].
 split; [reflexivity|]. split.
 - exact (trans encoded (trans (fequal enc data) (sym encoded'))).
 - intros p d hp hd. exact (children p d hd).
Qed.

(** Constructor interpretation supplies signature data by shadowing recursive
    fields. This is the forward operator correspondence, including a result
    predicate; the converse and generic expansion transport are separate. *)
Theorem telescope_source_constructor_step result_ok Q n i c bs (md : mutual_inductive_body)
 (g0 : genv) (R : vfam) :
 nb = #|md.(ind_bodies)| -> Valid n i -> c < kinds -> Matches i c ->
 (forall name instance valuation, g_const g0 name instance valuation ≡ g_const (g i) name instance valuation) ->
 genv_agree (fun name => negb (kn == name)) (gV g0 kn md R) (g i) ->
 rec_args_strong kn md [] (T c) ->
 Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (T c) ->
 tsat (gV g0 kn md R) (w i) (T c) (env i) bs -> #|bs| = context_assumptions (T c) ->
 result_ok i c bs ->
 (forall j args x, R (subst_instance_valuation (abstract_ind_instance md) (w i)) j args x -> Q (encode j args,x)) ->
 telescope_selected_operator result_ok Q (i,⟨tag (ctor_tag c);enc bs⟩).
Proof.
 intros count hi hc hm constants agreement independent lets typed length result recur.
 pose proof (telescope_local_QT n i c hi hc hm) as qt. rewrite count in qt.
 destruct (decomp kn md g0 (g i) (w i) R constants agreement n (T c) [] 0
   (env i) (env i) bs independent lets (fun _ _ => eqS_refl _) typed length
   qt) as [shadow_typed [merged children]].
 pose (bs0 := shadow kn (g i) (w i) (T c) (env i) bs).
 assert (decoded : telescope_fields c (enc bs0) ≡ bs0).
 { unfold telescope_fields. rw -(shadow_length kn (g i) (w i) (T c) (env i) bs). apply dec_enc. }
 exists c. split; [apply lt_ltS; exact hc|]. exists (enc bs0). split.
 - apply ZFincomp. split; [|exact hm]. apply in_tset. exists bs0. split; [reflexivity|].
   split; [unfold bs0; rw shadow_length; reflexivity|exact shadow_typed].
 - exists (hact (T c) bs 0). split.
   + intros p d hp hd. unfold telescope_child.
     refine (transpS (fun l => Q (encode (cbw (T c) 0 p)
       (cargw kn (g i) (w i) (T c) (env i) l 0 p d),hact (T c) bs 0 p d)) (sym decoded) _).
     apply recur, children. exact (transpS (fun l => d ∈ domw kn (g i) (w i) (T c) (env i) l 0 p) decoded hd).
   + assert (restored : merge kn (g i) (w i) (T c) (env i) (telescope_fields c (enc bs0)) (hact (T c) bs 0) 0 ≡ bs).
     { exact (trans (fequal (fun l => merge kn (g i) (w i) (T c) (env i) l (hact (T c) bs 0) 0) decoded) merged). }
     split; [exact (transpS (result_ok i c) (sym restored) result)|].
     exact (sym (fequal (fun l => ⟨tag (ctor_tag c);enc l⟩) restored)).
Qed.

Section Selected.
Context (result_ok : ZFSet -> nat -> list ZFSet -> SProp) {I J : Set}
 (main_code : I -> ZFSet) (container_code : J -> ZFSet).
Definition telescope_selected_main X Y : nested_pred (I * ZFSet) :=
 fun ix => telescope_selected_operator result_ok (F.stratified_merge main_code container_code X Y) (main_code ix.1,ix.2).
Definition telescope_selected_container X Y : nested_pred (J * ZFSet) :=
 fun ix => telescope_selected_operator result_ok (F.stratified_merge main_code container_code X Y) (container_code ix.1,ix.2).
Lemma telescope_selected_main_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (telescope_selected_main X Y) (telescope_selected_main X' Y').
Proof. intros xx yy ix. apply telescope_selected_mono, F.stratified_merge_mono; assumption. Qed.
Lemma telescope_selected_container_mono X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (telescope_selected_container X Y) (telescope_selected_container X' Y').
Proof. intros xx yy ix. apply telescope_selected_mono, F.stratified_merge_mono; assumption. Qed.
Theorem telescope_selected_nested_set_model (main_level : I -> nat) (container_level : J -> nat)
 (main_valid : forall i, Valid (main_level i) (main_code i))
 (container_valid : forall j, Valid (container_level j) (container_code j)) :
 exS (I -> ZFSet) (fun Main => exS (J -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 (main_level i)) ∧ (forall i, Container i ∈ 𝕍 (container_level i)) ∧
 (forall i x, x ∈ Main i ↔ nested_main telescope_selected_main telescope_selected_container (i,x)) ∧
 (forall j x, x ∈ Container j ↔ nested_container telescope_selected_container (fun ix => ix.2 ∈ Main ix.1) (j,x)))).
Proof.
 refine (F.stratified_suboperator_set_model kinds telescope_positions telescope_data telescope_domain telescope_child telescope_value Valid
 telescope_child_valid telescope_data_small telescope_domain_small telescope_value_ext telescope_value_small telescope_value_inj
 main_code container_code main_level container_level main_valid container_valid
 telescope_selected_main telescope_selected_container telescope_selected_main_mono telescope_selected_container_mono _ _).
 - intros X Y [i x] hx. exact (telescope_selected_bound result_ok _ _ hx).
 - intros X Y [i x] hx. exact (telescope_selected_bound result_ok _ _ hx).
Qed.
End Selected.

Theorem telescope_nested_set_model {I J : Set} (main_code : I -> ZFSet) (container_code : J -> ZFSet)
 (main_level : I -> nat) (container_level : J -> nat)
 (main_valid : forall i, Valid (main_level i) (main_code i))
 (container_valid : forall j, Valid (container_level j) (container_code j)) :
 exS (I -> ZFSet) (fun Main => exS (J -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 (main_level i)) ∧ (forall i, Container i ∈ 𝕍 (container_level i)) ∧
 (forall i x, x ∈ Main i ↔ nested_main
   (F.stratified_main_operator kinds telescope_positions telescope_data telescope_domain telescope_child telescope_value main_code container_code)
   (F.stratified_container_operator kinds telescope_positions telescope_data telescope_domain telescope_child telescope_value main_code container_code) (i,x)) ∧
 (forall j x, x ∈ Container j ↔ nested_container
   (F.stratified_container_operator kinds telescope_positions telescope_data telescope_domain telescope_child telescope_value main_code container_code)
   (fun ix => ix.2 ∈ Main ix.1) (j,x)))).
Proof.
 exact (F.stratified_nested_set_model kinds telescope_positions telescope_data telescope_domain telescope_child telescope_value Valid
 telescope_child_valid telescope_data_small telescope_domain_small telescope_value_ext telescope_value_small telescope_value_inj
 main_code container_code main_level container_level main_valid container_valid).
Qed.
End Signature.
End ModelNestedTelescopeSignature.
