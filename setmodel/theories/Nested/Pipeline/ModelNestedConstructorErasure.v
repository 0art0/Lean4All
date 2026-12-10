(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Mutual.ModelW.
Require MetaRocq.SetModel.Nested.Pipeline.ModelNested MetaRocq.SetModel.Nested.NestedFixedPoint.

Module ModelNestedSignature.
(** Constructor signatures for a nested family and its specialized container.
    The existing mutual W-bound supplies universe-small sets. The constructor
    obligations here still have to be derived from a PCUIC specialization;
    this module does not extend [only_supported]. *)
Import MetaRocq.SetModel.Core.SetLogic MetaRocq.SetModel.Core.SetTheory MetaRocq.SetModel.Mutual.ModelW MetaRocq.SetModel.Nested.Pipeline.ModelNested MetaRocq.SetModel.Nested.NestedFixedPoint.
Module ModelNestedSignature (Import Z : IZFU).
Module Import W := ModelW.ModelW Z.
Module N := ModelNested.ModelNested Z.
Import L.
Set Default Goal Selector "!".

(** [false] names the original family, [true] its container copy.
    Only family names are tagged; constructor VALUES are left unchanged. *)
Definition specialized_family_name (side : bool) i := ⟨ tag (if side then 1 else 0) ; i ⟩.
Definition specialized_select (X Y : nested_pred (ZFSet * ZFSet)) (side : bool) :=
 if side then Y else X.

Section Signature.
Context (K : ZFSet) (side : ZFSet -> bool) (bd NR : ZFSet -> ZFSet)
 (npos : ZFSet -> nat) (Dom : ZFSet -> nat -> ZFSet -> ZFSet)
 (cside : ZFSet -> nat -> ZFSet -> ZFSet -> bool)
 (cb : ZFSet -> nat -> ZFSet -> ZFSet -> ZFSet)
 (mkv : ZFSet -> ZFSet -> (nat -> ZFSet -> ZFSet) -> ZFSet).

Definition specialized_children X Y c nr h : SProp :=
 forall p d, p < npos c -> d ∈ Dom c p nr ->
 specialized_select X Y (cside c p nr d) (cb c p nr d, h p d).
Definition specialized_constructor_operator target X Y (ix : ZFSet * ZFSet) : SProp :=
 exS ZFSet (fun c => c ∈ K ∧ side c ≡ target ∧ bd c ≡ fst ix ∧
 exS ZFSet (fun nr => nr ∈ NR c ∧
 exS (nat -> ZFSet -> ZFSet) (fun h => specialized_children X Y c nr h ∧ snd ix ≡ mkv c nr h))).
Definition signature_main_operator := specialized_constructor_operator false.
Definition signature_container_operator := specialized_constructor_operator true.

Lemma specialized_constructor_mono target X X' Y Y' : nested_le X X' -> nested_le Y Y' ->
 nested_le (specialized_constructor_operator target X Y) (specialized_constructor_operator target X' Y').
Proof.
 intros inclX inclY [i x] [c [hc [hs [hi [nr [hnr [h [children eq]]]]]]]].
 exists c. split; [exact hc|]. split; [exact hs|]. split; [exact hi|].
 exists nr. split; [exact hnr|]. exists h. split; [|exact eq].
 intros p d hp hd. specialize (children p d hp hd).
 unfold specialized_select in *. destruct (cside c p nr d); [apply inclY|apply inclX]; exact children.
Qed.

Section Bound.
Context (n : nat)
 (hK : K ∈ 𝕍 n)
 (hNR : forall c, c ∈ K -> NR c ∈ 𝕍 n)
 (hDom : forall c p nr, c ∈ K -> p < npos c -> nr ∈ NR c -> Dom c p nr ∈ 𝕍 n)
 (hext : forall c nr h h', c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d) -> mkv c nr h ≡ mkv c nr h')
 (hsmall : forall c nr h, c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) -> mkv c nr h ∈ 𝕍 n)
 (hinj : forall c c' nr nr' h h', c ∈ K -> c' ∈ K ->
   specialized_family_name (side c) (bd c) ≡ specialized_family_name (side c') (bd c') ->
   nr ∈ NR c -> nr' ∈ NR c' ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < npos c' -> d ∈ Dom c' p nr' -> h' p d ∈ 𝕍 n) -> mkv c nr h ≡ mkv c' nr' h' ->
   c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d)).

Lemma specialized_signature_bound :
 exS (ZFSet -> ZFSet) (fun H => (forall i, H i ∈ 𝕍 n) ∧
 nested_le
  (mutual_operator signature_main_operator signature_container_operator
    (N.nested_bound (fun i => H (specialized_family_name false i))
                    (fun i => H (specialized_family_name true i))))
  (N.nested_bound (fun i => H (specialized_family_name false i))
                  (fun i => H (specialized_family_name true i)))).
Proof.
 destruct (W_bound_gen n K (fun c => specialized_family_name (side c) (bd c)) NR npos Dom
  (fun c p nr d => specialized_family_name (cside c p nr d) (cb c p nr d))
  mkv hK hNR hDom hext hsmall hinj) as [H [small closed]].
 exists H. split; [exact small|].
 intros [[i x]|[i x]] [c [hc [hs [hi [nr [hnr [h [children eq]]]]]]]];
   cbn in hs, hi, eq |- *;
   refine (transpS (fun x => x ∈ _) (sym eq) _);
   refine (transpS (fun s => mkv c nr h ∈ H (specialized_family_name s i)) hs _);
   refine (transpS (fun i => mkv c nr h ∈ H (specialized_family_name (side c) i)) hi _);
   apply closed; try assumption;
   intros p d hp hd; specialize (children p d hp hd);
   unfold specialized_select in children; destruct (cside c p nr d); exact children.
Qed.

(** No bound or monotonicity premise is left over: both are derived from the
    constructor signature. The ordinary container is instantiated with the
    actual main SETS, not an unrelated recursive predicate. *)
Theorem specialized_signature_set_model :
 exS (ZFSet -> ZFSet) (fun Main => exS (ZFSet -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 n) ∧ (forall i, Container i ∈ 𝕍 n) ∧
 (forall i x, x ∈ Main i ↔ nested_main signature_main_operator signature_container_operator (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container signature_container_operator
    (fun ix => snd ix ∈ Main (fst ix)) (i,x)) ∧
 (forall c nr h, c ∈ K -> nr ∈ NR c ->
    specialized_children (fun ix => snd ix ∈ Main (fst ix))
                         (fun ix => snd ix ∈ Container (fst ix)) c nr h ->
    mkv c nr h ∈ (if side c then Container else Main) (bd c)))).
Proof.
 destruct specialized_signature_bound as [H [small closed]].
 pose (BI := fun i => H (specialized_family_name false i)).
 pose (BJ := fun i => H (specialized_family_name true i)).
 pose (F := signature_main_operator). pose (G := signature_container_operator).
 pose (fm := specialized_constructor_mono false). pose (gm := specialized_constructor_mono true).
 pose (Main := N.nested_set F G BI).
 pose (Container := N.specialized_set F G BJ).
 assert (main : forall i x, x ∈ Main i ↔ nested_main F G (i,x)).
 { intros i x. exact (N.in_nested_set F G fm gm BI BJ closed i x). }
 assert (container : forall i x, x ∈ Container i ↔ specialized_container F G (i,x)).
 { intros i x. exact (N.in_specialized_set F G fm gm BI BJ closed i x). }
 exists Main, Container. split; [intro i; apply N.nested_set_small, small|].
 split; [intro i; apply N.specialized_set_small, small|]. split; [exact main|]. split.
 - intros i x. split; intro hx.
   + apply container in hx. refine (nested_container_mono G gm _ _ _ (i,x) hx).
     intros [j y] hy. exact (sndS (main j y) hy).
   + apply container. refine (nested_container_mono G gm _ _ _ (i,x) hx).
     intros [j y] hy. exact (fstS (main j y) hy).
 - intros c nr h hc hnr children.
   assert (rule : specialized_constructor_operator (side c)
     (nested_main F G) (specialized_container F G) (bd c, mkv c nr h)).
   { exists c. split; [exact hc|]. split; [reflexivity|]. split; [reflexivity|].
     exists nr. split; [exact hnr|]. exists h. split; [|reflexivity].
     intros p d hp hd. specialize (children p d hp hd).
     unfold specialized_select in *. destruct (cside c p nr d).
     - apply container. exact children.
     - apply main. exact children. }
   destruct (side c).
   + apply container. refine (nested_lfp_closed (G (nested_main F G)) _ _ rule).
     intros Y Y' incl. apply gm; [intros j hj; exact hj|exact incl].
   + apply main. exact (nested_lfp_closed (nested_operator F G) (nested_operator_mono F G fm gm) _ rule).
Qed.
End Bound.
End Signature.
End ModelNestedSignature.
End ModelNestedSignature.

(* ---- run 212: host file ModelNestedConstructorErasure.v ---- *)
(** Generated copies bind captures and residual parameters as constructor
    arguments. Their standard tuple encoding therefore differs from the source
    container's encoding. This module erases that administrative prefix while
    retaining injectivity within a family whose index determines the prefix.
    It does not identify ordinary target constructor interpretation with source
    interpretation, or assume a source-to-specialization typing theorem. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedExpansionNumbering NestedNumberedCompilation NestedCapturePruning NestedGenericCopyCaptures NestedGenericHeadCaptures.
From MetaRocq.SetModel Require Import GuardInst.
Import ModelNestedConstructorErasure.ModelNestedSignature.
Module ModelNestedConstructorErasure (Import Z : IZFU).
Include ModelNestedSignature.ModelNestedSignature Z.
Import W L.
Set Default Goal Selector "!".

Definition captured_family_index (prefix : list ZFSet) indices := ⟨enc prefix; indices⟩.
Definition erased_constructor_value prefix_count k (args : list ZFSet) :=
 ⟨tag k; enc (skipn prefix_count args)⟩.

Lemma enc_inj_strict xs ys : #|xs| ≡ #|ys| -> enc xs ≡ enc ys -> xs ≡ ys.
Proof.
 intros sizes encoded. refine (trans (sym (dec_enc xs)) _).
 exact (trans (fequal2 dec sizes encoded) (dec_enc ys)).
Qed.
Lemma captured_family_prefix_inj prefix prefix' indices indices' :
 #|prefix| ≡ #|prefix'| ->
 captured_family_index prefix indices ≡ captured_family_index prefix' indices' -> prefix ≡ prefix'.
Proof.
 intros sizes same. exact (enc_inj_strict _ _ sizes (fstS (pair_inj _ _ _ _ same))).
Qed.
Lemma erased_constructor_prefix k prefix fields :
 erased_constructor_value #|prefix| k (prefix ++ fields) ≡ ⟨tag k; enc fields⟩.
Proof. unfold erased_constructor_value. rw skipn_all_app. reflexivity. Qed.
(** Restoring shared parameters changes the administrative count, not the
    source constructor value. The ordinary constructor semantics already drops
    these shared arguments before the remaining erasure is performed. *)
Lemma erased_constructor_shared_parameters shared total k args :
 shared <= total ->
 erased_constructor_value (total - shared) k (skipn shared args) ≡
 erased_constructor_value total k args.
Proof.
 intro enough. unfold erased_constructor_value. rw skipn_skipn.
 replace (shared + (total - shared)) with total by lia. reflexivity.
Qed.

Lemma erased_constructor_source idecl k prefix fields :
 Sort.is_propositional idecl.(ind_sort) = false ->
 erased_constructor_value #|prefix| k (prefix ++ fields) ≡ ctor_val idecl k fields.
Proof. intro relevant. unfold ctor_val. rw relevant. apply erased_constructor_prefix. Qed.
Lemma erased_constructor_branch idecl k prefix fields :
 Sort.is_propositional idecl.(ind_sort) = false ->
 branch_bs idecl #|fields| (erased_constructor_value #|prefix| k (prefix ++ fields)) ≡ fields.
Proof.
 intro relevant. refine (trans (fequal (branch_bs idecl #|fields|)
   (erased_constructor_source _ _ _ _ relevant)) _). apply dec_ctor_val, relevant.
Qed.
Lemma erased_constructor_sem mdecl idecl k u v params prefix fields :
 #|params| = mdecl.(ind_npars) -> Sort.is_propositional idecl.(ind_sort) = false ->
 erased_constructor_value #|prefix| k (prefix ++ fields) ≡
 ctor_sem mdecl idecl k u v (params ++ fields).
Proof.
 intros count relevant. unfold ctor_sem. rw -count skipn_all_app.
 apply erased_constructor_source, relevant.
Qed.

(** Reinsert the family-determined administrative arguments when a generated
    branch binds them. This is a decoder equation, not equality of the two
    standard constructor encodings. *)
Lemma erased_branch_values idecl k prefix fields :
 Sort.is_propositional idecl.(ind_sort) = false ->
 (prefix ++ branch_bs idecl #|fields|
   (erased_constructor_value #|prefix| k (prefix ++ fields))) ≡ (prefix ++ fields).
Proof. intro relevant. exact (fequal (List.app prefix) (erased_constructor_branch _ _ _ _ relevant)). Qed.

Lemma erased_branch_environment g v P T env idecl k prefix fields :
 #|prefix| = context_assumptions P -> Sort.is_propositional idecl.(ind_sort) = false ->
 forall i,
 tenv g v (P ++ T) env (prefix ++ branch_bs idecl #|fields|
   (erased_constructor_value #|prefix| k (prefix ++ fields))) i ≡
 tenv g v T (tenv g v P env prefix) fields i.
Proof.
 intros count relevant i.
 refine (trans (fequal (fun args => tenv g v (P ++ T) env args i)
   (erased_branch_values _ _ _ _ relevant)) _).
 refine (trans (tenv_app g v P T env (prefix ++ fields) i) _).
 rw -count skipn_all_app. apply tenv_ext. intro j.
 apply tenv_args_app. lia.
Qed.
Lemma erased_branch_interpretation g v P T env idecl k prefix fields body :
 #|prefix| = context_assumptions P -> Sort.is_propositional idecl.(ind_sort) = false ->
 interp g v (tenv g v (P ++ T) env (prefix ++ branch_bs idecl #|fields|
   (erased_constructor_value #|prefix| k (prefix ++ fields)))) body ≡
 interp g v (tenv g v T (tenv g v P env prefix) fields) body.
Proof. intros count relevant. apply interp_ext, erased_branch_environment; assumption. Qed.

Lemma erased_constructor_small n k prefix fields :
 all_in (fun x => x ∈ 𝕍 n) fields ->
 erased_constructor_value #|prefix| k (prefix ++ fields) ∈ 𝕍 n.
Proof.
 intro small. refine (transpS (fun x => x ∈ 𝕍 n) (sym (erased_constructor_prefix _ _ _)) _).
 apply setMkPair_sorting; [apply tag_in_univ|apply enc_in_univ, small].
Qed.
Lemma retained_capture_changes_value k capture :
 ⟨tag k; enc [capture]⟩ ≡ ⟨tag k; enc []⟩ -> FalseS.
Proof. intro same. exact (pair_not_empty _ _ (sndS (pair_inj _ _ _ _ same))). Qed.

(** Once the family fixes the prefix, erasing it loses no information among
    constructors of that family. Lengths are strict equalities, so no bridge
    from SProp to Prop or extensionality axiom is needed. *)
Lemma erased_constructor_recovers prefix prefix' indices indices' k k' fields fields' :
 #|prefix| ≡ #|prefix'| -> #|fields| ≡ #|fields'| ->
 captured_family_index prefix indices ≡ captured_family_index prefix' indices' ->
 erased_constructor_value #|prefix| k (prefix ++ fields) ≡
 erased_constructor_value #|prefix'| k' (prefix' ++ fields') ->
 k ≡ k' ∧ (prefix ++ fields) ≡ (prefix' ++ fields').
Proof.
 intros prefix_sizes field_sizes family values.
 pose proof (captured_family_prefix_inj _ _ _ _ prefix_sizes family) as prefixes.
 pose proof (trans (sym (erased_constructor_prefix _ _ _))
   (trans values (erased_constructor_prefix _ _ _))) as same.
 destruct (pair_inj _ _ _ _ same) as [tags tuples]. split; [exact (tag_inj _ _ tags)|].
 exact (fequal2 (@List.app ZFSet) prefixes (enc_inj_strict _ _ field_sizes tuples)).
Qed.
Section EmittedValues.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Theorem emitted_copy_source_constructor table entry plan output k v params captures residual fields :
 nested_emit_copy Σ owner target md u protected table entry plan = Some output ->
 #|captures| = capture_count (ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2) ->
 #|residual| = (gco_block _ _ _ _ plan.π1).(ind_npars) - gco_uniform _ _ _ _ plan.π1 ->
 #|params| = (gco_block _ _ _ _ plan.π1).(ind_npars) ->
 Sort.is_propositional (gco_body _ _ _ _ plan.π1).(ind_sort) = false ->
 erased_constructor_value output.(ncompiled_erased_prefix) k ((captures ++ residual) ++ fields) ≡
 ctor_sem (gco_block _ _ _ _ plan.π1) (gco_body _ _ _ _ plan.π1) k
   entry.2.(nncopy_instance) v (params ++ fields).
Proof.
 intros emitted captures_length residual_length params_length relevant.
 rw (nested_emit_copy_erased_prefix Σ owner target md u protected table entry plan output emitted).
 replace (capture_count (ghcp_mask _ _ _ _ _ _ _ _ _ plan.π2.π2) +
   ((gco_block _ _ _ _ plan.π1).(ind_npars) - gco_uniform _ _ _ _ plan.π1))
   with #|(captures ++ residual)| by (rw length_app; congruence).
 apply erased_constructor_sem; assumption.
Qed.
End EmittedValues.

Section SignatureErasure.
Context (K : ZFSet) (side : ZFSet -> bool) (bd NR : ZFSet -> ZFSet)
 (npos : ZFSet -> nat) (Dom : ZFSet -> nat -> ZFSet -> ZFSet)
 (cside : ZFSet -> nat -> ZFSet -> ZFSet -> bool)
 (cb : ZFSet -> nat -> ZFSet -> ZFSet -> ZFSet)
 (constructor : ZFSet -> nat) (prefix : ZFSet -> ZFSet -> list ZFSet)
 (indices : ZFSet -> ZFSet -> ZFSet)
 (fields : ZFSet -> ZFSet -> (nat -> ZFSet -> ZFSet) -> list ZFSet)
 (prefix_arity : ZFSet -> nat) (field_arity : ZFSet -> nat -> nat).
Definition erased_signature_value c nr h :=
 erased_constructor_value #|prefix c nr| (constructor c) (prefix c nr ++ fields c nr h).
Definition full_signature_value c nr h :=
 ⟨tag (constructor c); enc (prefix c nr ++ fields c nr h)⟩.
Context (n : nat)
 (hK : K ∈ 𝕍 n)
 (hNR : forall c, c ∈ K -> NR c ∈ 𝕍 n)
 (hDom : forall c p nr, c ∈ K -> p < npos c -> nr ∈ NR c -> Dom c p nr ∈ 𝕍 n)
 (hprefix : forall c nr, c ∈ K -> nr ∈ NR c ->
   bd c ≡ captured_family_index (prefix c nr) (indices c nr))
 (hprefix_arity : forall c nr, c ∈ K -> nr ∈ NR c -> #|prefix c nr| ≡ prefix_arity (bd c))
 (hfields_arity : forall c nr h, c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   #|fields c nr h| ≡ field_arity (bd c) (constructor c))
 (hfields_ext : forall c nr h h', c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d) ->
   fields c nr h ≡ fields c nr h')
 (hfields_small : forall c nr h, c ∈ K -> nr ∈ NR c ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   all_in (fun x => x ∈ 𝕍 n) (fields c nr h))
 (hfull_inj : forall c c' nr nr' h h', c ∈ K -> c' ∈ K ->
   specialized_family_name (side c) (bd c) ≡ specialized_family_name (side c') (bd c') ->
   nr ∈ NR c -> nr' ∈ NR c' ->
   (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
   (forall p d, p < npos c' -> d ∈ Dom c' p nr' -> h' p d ∈ 𝕍 n) ->
   full_signature_value c nr h ≡ full_signature_value c' nr' h' ->
   c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d)).

Lemma erased_signature_injective c c' nr nr' h h' : c ∈ K -> c' ∈ K ->
 specialized_family_name (side c) (bd c) ≡ specialized_family_name (side c') (bd c') ->
 nr ∈ NR c -> nr' ∈ NR c' ->
 (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ∈ 𝕍 n) ->
 (forall p d, p < npos c' -> d ∈ Dom c' p nr' -> h' p d ∈ 𝕍 n) ->
 erased_signature_value c nr h ≡ erased_signature_value c' nr' h' ->
 c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, p < npos c -> d ∈ Dom c p nr -> h p d ≡ h' p d).
Proof.
 intros hc hc' family hnr hnr' hh hh' same.
 pose proof (sndS (pair_inj _ _ _ _ family)) as same_bd.
 assert (same_tag : constructor c ≡ constructor c').
 { unfold erased_signature_value in same.
   exact (tag_inj _ _ (fstS (pair_inj _ _ _ _
     (trans (sym (erased_constructor_prefix _ _ _))
       (trans same (erased_constructor_prefix _ _ _)))))). }
 assert (same_prefix_size : #|prefix c nr| ≡ #|prefix c' nr'|).
 { exact (trans (hprefix_arity _ _ hc hnr)
     (trans (fequal prefix_arity same_bd) (sym (hprefix_arity _ _ hc' hnr')))). }
 assert (same_field_size : #|fields c nr h| ≡ #|fields c' nr' h'|).
 { exact (trans (hfields_arity _ _ _ hc hnr hh)
     (trans (fequal2 field_arity same_bd same_tag) (sym (hfields_arity _ _ _ hc' hnr' hh')))). }
 assert (same_index : captured_family_index (prefix c nr) (indices c nr) ≡
   captured_family_index (prefix c' nr') (indices c' nr')).
 { exact (trans (sym (hprefix _ _ hc hnr)) (trans same_bd (hprefix _ _ hc' hnr'))). }
 destruct (erased_constructor_recovers _ _ _ _ _ _ _ _ same_prefix_size same_field_size same_index same)
   as [tag_eq values_eq].
 apply (hfull_inj c c' nr nr' h h' hc hc' family hnr hnr' hh hh').
 exact (fequal2 setMkPair (fequal tag tag_eq) (fequal enc values_eq)).
Qed.

Theorem erased_specialized_signature_set_model :
 exS (ZFSet -> ZFSet) (fun Main => exS (ZFSet -> ZFSet) (fun Container =>
 (forall i, Main i ∈ 𝕍 n) ∧ (forall i, Container i ∈ 𝕍 n) ∧
 (forall i x, x ∈ Main i ↔ nested_main
   (signature_main_operator K side bd NR npos Dom cside cb erased_signature_value)
   (signature_container_operator K side bd NR npos Dom cside cb erased_signature_value) (i,x)) ∧
 (forall i x, x ∈ Container i ↔ nested_container
   (signature_container_operator K side bd NR npos Dom cside cb erased_signature_value)
   (fun ix => snd ix ∈ Main (fst ix)) (i,x)) ∧
 (forall c nr h, c ∈ K -> nr ∈ NR c ->
   specialized_children npos Dom cside cb (fun ix => snd ix ∈ Main (fst ix))
     (fun ix => snd ix ∈ Container (fst ix)) c nr h ->
   erased_signature_value c nr h ∈ (if side c then Container else Main) (bd c)))).
Proof.
 apply specialized_signature_set_model; try assumption.
 - intros c nr h h' hc hnr hh agree. unfold erased_signature_value.
   refine (trans (erased_constructor_prefix _ _ _) _).
   refine (trans _ (sym (erased_constructor_prefix _ _ _))).
   exact (fequal (fun xs => ⟨tag (constructor c); enc xs⟩) (hfields_ext _ _ _ _ hc hnr hh agree)).
 - intros c nr h hc hnr hh. apply erased_constructor_small, hfields_small; assumption.
 - exact erased_signature_injective.
Qed.
End SignatureErasure.
End ModelNestedConstructorErasure.
