(* Distributed under the terms of the MIT license. *)
(** * Route (b1): the MVP compiler satisfies the copy certificate

    For every occurrence [k] of a source compiled by
    [NestedMvpCompile.mvp_compile], the copies of the container bodies
    satisfy the M5 certificate [nested_copy_certb] of
    [ModelNestedSupportedCorr.v] ([mvp_compile_copy_certb]).  The premises
    are syntactic and decidable: the container fields are [wfm]-scoped,
    do not name the target, and name their own block only at existing
    bodies ([mvp_container_fields_ok]); the occurrence arguments name the
    target only at original bodies. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualSyntax
 NestedMutualDeclarations NestedMvpCompile NestedMvpTarget ModelNestedBlockRealization ModelNestedSupportedCorr.
From MetaRocq.SetModel Require ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
Set Default Goal Selector "!".

Module ModelNestedMvpCorr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGenericBlockRealization.ModelGenericBlockRealization Z C.
Section WithOrc1.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf} (hft : NestedMvpCompile.mvp_ftl = []).


Lemma rels_eqb_refl ks : rels_eqb ks (map tRel ks) = true.
Proof. induction ks; cbn; [reflexivity|]. now rewrite Nat.eqb_refl IHks. Qed.

Lemma rels_eqb_eq ks args : rels_eqb ks args = (args == map tRel ks).
Proof.
  destruct (eqb_spec args (map tRel ks)) as [->|ne]; [apply rels_eqb_refl|].
  destruct (rels_eqb ks args) eqn:e; [|reflexivity]. now apply rels_eqb_spec in e.
Qed.

Lemma params_at_eqb_split args n d :
  (args == mvp_params_at n d) = (firstn n args == mvp_params_at n d) && (#|args| == n).
Proof.
  have hl : #|mvp_params_at n d| = n by rewrite /mvp_params_at length_map length_seq.
  destruct (eqb_spec args (mvp_params_at n d)) as [->|ne].
  - have -> : firstn n (mvp_params_at n d) = mvp_params_at n d by rewrite -{1}hl firstn_all.
    rewrite hl. destruct (eqb_spec n n); [|congruence]. now rewrite andb_true_r eqb_refl.
  - destruct (eqb_spec (firstn n args) (mvp_params_at n d)) as [e|]; [|reflexivity].
    destruct (eqb_spec #|args| n) as [e'|]; [|reflexivity]. exfalso. apply ne.
    rewrite -e -e'. symmetry. apply firstn_all.
Qed.

Lemma uniform_rec_mvp kn sel uv n ics d t : (forall b, nth b ics 0 = 0) ->
  uniform_rec kn sel uv n d t =
  match mvp_uniform_rec kn uv n ics d t with Some (b, _) => if sel b then Some b else None | None => None end.
Proof.
  intros hf. destruct t; try reflexivity. cbn [uniform_rec mvp_uniform_rec].
  rewrite rels_eqb_eq hf Nat.add_0_r.
  change (map tRel (map (fun p => d + (n - S p)) (seq 0 n))) with (map tRel (map (fun p => d + (n - S p)) (seq 0 n))).
  rewrite map_map. change (map (fun x => tRel (d + (n - S x))) (seq 0 n)) with (mvp_params_at n d).
  rewrite params_at_eqb_split.
  destruct (inductive_mind ind == kn), (ui == uv), (firstn n args == mvp_params_at n d), (#|args| == n); cbn;
    destruct (sel (inductive_ind ind)); reflexivity.
Qed.

Definition to_fk (k : mvp_field_kind) : field_kind :=
  match k with mk_rec b _ => fk_rec b | mk_pi na s1 s2 X b _ => fk_pi na s1 s2 X b | mk_fixed => fk_fixed end.

Lemma classify_mvp kn uv n ics d t : (forall b, nth b ics 0 = 0) ->
  classify_field kn (fun _ => true) uv n d t = to_fk (mvp_classify kn uv n ics d t).
Proof.
  intros hf. unfold classify_field, mvp_classify. rewrite !(uniform_rec_mvp _ _ _ _ ics) //.
  destruct (mvp_uniform_rec kn uv n ics d t) as [[]|]; [reflexivity|].
  destruct t as [| | | | |na s1 s2 X B| | | | | | | | | | | | | literal_family literal_payload ]; try reflexivity.
  destruct (Sort.is_propositional s2); [reflexivity|]. rewrite (uniform_rec_mvp _ _ _ _ ics) //.
  destruct (mvp_uniform_rec kn uv n ics (S d) B) as [[]|]; reflexivity.
Qed.

Lemma uniform_rec_canonical kn sel uv n d j : sel j = true ->
  uniform_rec kn sel uv n d (tInd (mkInd kn j) uv (mvp_params_at n d)) = Some j.
Proof.
  intros hs. rewrite (uniform_rec_mvp _ _ _ _ []); [now intros []|].
  rewrite mvp_uniform_rec_canonical; [now destruct j|]. now rewrite hs.
Qed.

Lemma classify_canonical kn sel uv n d j : sel j = true ->
  classify_field kn sel uv n d (tInd (mkInd kn j) uv (mvp_params_at n d)) = fk_rec j.
Proof. intros hs. unfold classify_field. now rewrite uniform_rec_canonical. Qed.

Lemma classify_canonical_pi kn sel uv n d j na s1 s2 X : sel j = true -> Sort.is_propositional s2 = false ->
  classify_field kn sel uv n d (tProd na s1 s2 X (tInd (mkInd kn j) uv (mvp_params_at n (S d)))) =
  fk_pi na s1 s2 X j.
Proof.
  intros hs hp. unfold classify_field. rewrite (uniform_rec_mvp _ _ _ _ []); [now intros []|]. cbn [mvp_uniform_rec].
  now rewrite hp uniform_rec_canonical.
Qed.

Lemma spine_rec_none target o sel uv n d t :
  mvp_spine_below target o t = true -> (forall j, sel j = true -> o <= j) ->
  uniform_rec target sel uv n d t = None.
Proof.
  intros spine hsel. rewrite (uniform_rec_mvp _ _ _ _ []); [now intros []|]. destruct t; try reflexivity.
  cbn in spine. cbn [mvp_uniform_rec].
  destruct (eqb_spec (inductive_mind ind) target) as [e|]; cbn; [|reflexivity].
  move: spine => /= spine.
  destruct (_ && _ && _); cbn; [|reflexivity].
  destruct (sel (inductive_ind ind)) eqn:es; [|reflexivity].
  apply hsel in es. apply Nat.ltb_lt in spine. lia.
Qed.

Lemma classify_spine_fixed target o sel uv n d t :
  mvp_spine_below target o t = true -> (forall j, sel j = true -> o <= j) ->
  classify_field target sel uv n d t = fk_fixed.
Proof.
  intros spine hsel. unfold classify_field. rewrite (spine_rec_none target o) //.
  destruct t as [| | | | |na s1 s2 X B| | | | | | | | | | | | | literal_family literal_payload ]; try reflexivity. destruct (Sort.is_propositional s2); [reflexivity|].
  rewrite (spine_rec_none target o) //.
Qed.

(** ** The certificate for one occurrence *)

Fixpoint mvp_container_fields_ok (C target : kername) (w n : nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => wfm (fun _ => true) (q + n) d.(decl_type) && no_ind_occ target d.(decl_type) &&
      mvp_spine_below C w d.(decl_type) && mvp_container_fields_ok C target w n (S q) T
  end.

Section Occurrence.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (k : mvp_key) (cmd : mutual_inductive_body).
(* Run 30 (S2): the certificate is the one of the compiler without lifted
   reference fields. *)
Context (hssw : NestedMvpIContainer.mvp_ssw = false).
Let o := #|md.(ind_bodies)|.
Let mt := mvp_compile Σ kn target md.
Let u := mvp_instance md.
Let Cn := k.1.1.
Let w := #|cmd.(ind_bodies)|.
Let base := mvp_base Σ kn target md k.
Definition mvp_copy_indices : list nat := map (fun b => o + base + b) (seq 0 w).
Definition mvp_target_selection (j : nat) : bool := o <=? j.

Lemma mvp_compile_npars : mt.(ind_npars) = mvp_npars md.
Proof. cbn. now rewrite /mvp_params List.length_rev length_map. Qed.

Context (hargs : forallb (mvp_spine_below target o) k.2) (hfree : mvp_index_free cmd).
(* G6b (v1 gate): the key carries no captures. *)
Context (hcaps : mvp_key_caps Σ kn target md k = []).
(* G6 (A): the non-indexed certificate has no β-reduct case; it is only
   used for occurrences without a lambda redex. *)
Context (hnob : forall q tc, mvp_beta target (subst (List.rev k.2) q tc@[k.1.2]) = None).

(* G7e (E4): without captures the copy keeps the container's sorts. *)
Lemma mvp_capfree_sorts_ok : mvp_cap_sorts_okb (mvp_key_caps Σ kn target md k) k.1.2 cmd = true.
Proof. rewrite hcaps. apply mvp_cap_sorts_okb_nil. Qed.

Lemma mvp_capfree_key_sort s : mvp_key_sort Σ kn target md k cmd s = s.
Proof. exact (mvp_key_sort_id _ _ _ _ _ _ _ mvp_capfree_sorts_ok). Qed.

(** E2 stage 3 (K1): without β-fields, no field crosses a lift. *)
Lemma mvp_capfree_noup q T : mvp_fields_noupb target k q T = true.
Proof.
  induction T as [|d T IH] in q |- *; [reflexivity|]. cbn [mvp_fields_noupb]. rewrite IH andb_true_r.
  destruct (mvp_beta_src target _) as [s|] eqn:e; [|reflexivity].
  destruct (mvp_beta_src_some _ _ _ e) as [_ [t' e']]. by rewrite hnob in e'.
Qed.

Lemma mvp_copy_field_certb q tc :
  wfm (fun _ => true) (q + cmd.(ind_npars)) tc -> no_ind_occ target tc ->
  mvp_spine_below Cn w tc ->
  nested_field_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 k.1.2 q tc
    (nested_field_target target u o (mvp_copy_field Σ kn target md Cn cmd k q tc)) = true.
Proof.
  intros hw hno hsp. unfold nested_field_certb. rewrite (classify_mvp _ _ _ (mvp_icounts cmd)) //. rewrite /mvp_copy_field hcaps /mvp_copy_field_m.
  rewrite mvp_compile_npars.
  have selj : forall j, mvp_target_selection j = true -> o <= j.
  { intros j. unfold mvp_target_selection. now move/Nat.leb_le. }
  have copy : forall b, b < w -> nth_error mvp_copy_indices b = Some (o + (base + b)).
  { intros b hb. rewrite /mvp_copy_indices nth_error_map nth_error_seq.
    destruct (Nat.ltb_spec b w); [|lia]. cbn. f_equal. lia. }
  destruct (mvp_classify Cn (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc) eqn:ec; cbn [to_fk].
  - apply mvp_classify_rec_free in ec as [-> ->]; [|exact hfree]. cbn in hsp. rewrite eqb_refl in hsp. cbn in hsp.
    apply Nat.ltb_lt in hsp. cbn [nested_field_target]. rewrite app_nil_r.
    rewrite (classify_canonical target) /mvp_target_selection; [apply/Nat.leb_le; lia|].
    rewrite (copy b hsp). apply eqb_refl.
  - destruct (mvp_classify_pi_free _ _ _ _ _ _ _ _ _ _ _ _ hfree ec) as [-> [hp ->]]. cbn in hsp. rewrite eqb_refl in hsp.
    cbn in hsp. apply Nat.ltb_lt in hsp. cbn [nested_field_target]. rewrite app_nil_r mvp_capfree_key_sort.
    rewrite (classify_canonical_pi target) /mvp_target_selection //; [apply/Nat.leb_le; lia|by destruct s2; try discriminate|].
    rewrite (copy b hsp) !eqb_refl /=. cbn in hw. move/andP: hw=> [hX _]. now rewrite hX.
  - rewrite hssw mvp_fix_red_b_false /mvp_fix_red hnob /mvp_ftcert hft ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target.
    rewrite (classify_spine_fixed target o) //.
    { apply mvp_spine_below_subst; [now rewrite forallb_rev|].
      by rewrite PCUICNestedPositivitySyntax.PCUICPositivityPreservation.no_ind_occ_subst_instance. }
    now rewrite hw eqb_refl.
Qed.

(** ** Lifting to constructors, bodies and the whole certificate *)

Lemma mvp_copy_fields_certb q T result :
  mvp_container_fields_ok Cn target w cmd.(ind_npars) q T ->
  nested_fields_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 k.1.2 q T
    (nested_constructor_fields target u o (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q (mvp_inst_sorts k.1.2 T) result)) = true.
Proof.
  induction T as [|d T IH] in q |- *; [reflexivity|]. cbn [mvp_container_fields_ok].
  move/andP=> [/andP [/andP [hw hno] hsp] hT]. cbn [mvp_inst_sorts map mvp_fields nested_constructor_fields nested_fields_certb decl_type].
  change (map _ T) with (mvp_inst_sorts k.1.2 T).
  now rewrite mvp_copy_field_certb // IH.
Qed.

Definition mvp_container_ok : bool :=
  forallb (fun bc => forallb (fun c => mvp_container_fields_ok Cn target w cmd.(ind_npars) 0 (List.rev c.(cstr_args)))
    bc.(ind_ctors)) cmd.(ind_bodies).

Context (hin : In k (mvp_keys Σ kn target md)) (hc : mvp_container Σ k = Some cmd)
  (hok : mvp_container_ok)
  (hcfree : forallb (fun bc => forallb (fun c => is_nil c.(cstr_indices)) bc.(ind_ctors)) cmd.(ind_bodies)).

Lemma mvp_compile_copy_certb :
  nested_copy_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 k.1.2 = true.
Proof.
  unfold nested_copy_certb.
  enough (forall b0 bs, b0 + #|bs| = w -> skipn b0 cmd.(ind_bodies) = bs ->
    nested_copies_certb Cn cmd (fun _ => true) target mt mvp_target_selection mvp_copy_indices k.2 k.1.2 b0
      (map (fun b => o + base + b) (seq b0 #|bs|)) = true) as H.
  { exact (H 0 cmd.(ind_bodies) eq_refl eq_refl). }
  intros b0 bs. induction bs as [|bc bs IH] in b0 |- *; intros hl hs; [reflexivity|].
  cbn [length seq map nested_copies_certb]. rewrite (IH (S b0)); [cbn in hl; lia| |].
  { have -> : S b0 = b0 + 1 by lia. rewrite -(skipn_skipn 1 b0) hs. reflexivity. }
  rewrite andb_true_r /nested_body_certb /mvp_target_selection.
  have hb : nth_error cmd.(ind_bodies) b0 = Some bc.
  { rewrite -(Nat.add_0_r b0) -nth_error_skipn hs. reflexivity. }
  have -> : o + base + b0 = o + (base + b0) by lia.
  rewrite hb (mvp_compile_body Σ kn target md k cmd b0 bc hin hc hb).
  have -> : (o <=? o + (base + b0)) = true by apply Nat.leb_le; lia.
  cbn [andb ind_ctors nested_declaration_body mvp_copy_body nbv_constructors].
  move: hcfree => /forallb_forall /(_ bc (nth_error_In _ _ hb)).
  move: hok => /forallb_forall /(_ bc (nth_error_In _ _ hb)).
  induction bc.(ind_ctors) as [|c cs IHc]; [reflexivity|]. cbn [forallb map nested_ctors_certb].
  move/andP=> [hf hcs] /andP [_ hcis]. rewrite IHc // andb_true_r.
  cbn [nested_declaration_constructor mvp_copy_constructor cstr_args fst snd].
  rewrite (mvp_copy_sorts_id _ _ _ _ _ _ _ _ _ hssw mvp_capfree_sorts_ok (mvp_capfree_noup _ _)) ?mvp_capfree_key_sort.
  rewrite hcaps. cbn [nested_parameters_prepend length].
  rewrite mvp_inst_sorts_rev'.
  rewrite List.rev_involutive.
  move: (mvp_copy_fields_certb 0 _ (fun q => mvp_params_at (mvp_npars md) q ++ mvp_copy_cindices k c q) hf). by rewrite /mvp_originals length_map.
Qed.

End Occurrence.

(** ** All copies of the compiled block certify *)

(** Decidable per-occurrence check: the container exists, its fields are
    well formed, do not mention the target and only reach the container's own
    bodies through their spines, and the occurrence's actual parameters only
    reach the originals of the target through their spines.  It is checked on
    the compiled keys; the discharge from typing and freshness of [target] is
    listed in the handoff (route (b), b1). *)
Definition mvp_key_certb Σ (target : kername) md (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => forallb (mvp_spine_below target #|md.(ind_bodies)|) k.2 && mvp_container_ok target k cmd
  | None => false
  end.

Definition mvp_occurrences_okb Σ kn target md : bool :=
  forallb (mvp_key_certb Σ target md) (mvp_keys Σ kn target md).

Theorem mvp_compile_copies_certb Σ kn target md : NestedMvpIContainer.mvp_cx = false ->
  NestedMvpIContainer.mvp_ssw = false -> mvp_occurrences_okb Σ kn target md ->
  mvp_copy_okb Σ kn target md -> mvp_deps_okb Σ kn target md ->
  forall k, In k (mvp_keys Σ kn target md) ->
  forall cmd, mvp_container Σ k = Some cmd -> mvp_index_free cmd ->
  forallb (fun bc => forallb (fun c => is_nil c.(cstr_indices)) bc.(ind_ctors)) cmd.(ind_bodies) ->
  (forall q tc, mvp_beta target (subst (List.rev k.2) q tc@[k.1.2]) = None) ->
    nested_copy_certb k.1.1 cmd (fun _ => true) target (mvp_compile Σ kn target md)
      (mvp_target_selection md) (mvp_copy_indices Σ kn target md k cmd) k.2 k.1.2 = true.
Proof.
  intros hcx hssw hok hcopy hdeps k hk cmd hc hfree hcfree hnob. move: hok => /forallb_forall /(_ k hk). rewrite /mvp_key_certb hc.
  move/andP=> [hargs hcok].
  have hcaps := mvp_copy_okb_key_caps_nil Σ kn target md k cmd hcx hcopy hdeps hk hc.
  exact (mvp_compile_copy_certb Σ kn target md k cmd hssw hargs hfree hcaps hnob hk hc hcok hcfree).
Qed.
(** ** G5: the indexed certificate of the compiled copies *)

Definition to_ik (k : mvp_field_kind) : ifield_kind :=
  match k with mk_rec b idx => ik_rec b idx | mk_pi na s1 s2 X b idx => ik_pi na s1 s2 X b idx | mk_fixed => ik_fixed end.

(** The compiler only classifies a container reference as recursive when it
    has as many index arguments as the container body has indices; the
    model classification [classify_ifield] does not count.  The count check
    makes them agree. *)
Definition mvp_count_at (C : kername) (uv : Instance.t) (n : nat) (ics : list nat) (d : nat) (t : term) : bool :=
  match indexed_rec C (fun _ => true) uv n d t with Some (b, idx) => #|idx| == nth b ics 0 | None => true end.
Definition mvp_countb C uv n ics d t : bool :=
  mvp_count_at C uv n ics d t &&
  match t with tProd _ _ _ _ B => mvp_count_at C uv n ics (S d) B | _ => true end.

Lemma params_at_rels n d : map tRel (map (fun p => d + (n - S p)) (seq 0 n)) = mvp_params_at n d.
Proof. by rewrite /mvp_params_at map_map. Qed.

Lemma indexed_rec_mvp C uv n ics d t : mvp_count_at C uv n ics d t ->
  indexed_rec C (fun _ => true) uv n d t = mvp_uniform_rec C uv n ics d t.
Proof.
  rewrite /mvp_count_at. destruct t; try reflexivity. cbn [indexed_rec mvp_uniform_rec].
  rewrite rels_eqb_eq params_at_rels andb_true_r.
  destruct (inductive_mind ind == C), (ui == uv); cbn; try reflexivity.
  destruct (eqb_spec (firstn n args) (mvp_params_at n d)) as [e|]; cbn; [|reflexivity].
  have hl : #|firstn n args| = n by rewrite e /mvp_params_at length_map length_seq.
  rewrite length_firstn in hl.
  move/Nat.eqb_eq. rewrite length_skipn => h.
  have -> : (#|args| == n + nth (inductive_ind ind) ics 0) = true by apply Nat.eqb_eq; lia.
  reflexivity.
Qed.

Lemma classify_ifield_mvp C uv n ics d t : mvp_countb C uv n ics d t ->
  classify_ifield C (fun _ => true) uv n d t = to_ik (mvp_classify C uv n ics d t).
Proof.
  move/andP=> [h1 h2]. rewrite /classify_ifield /mvp_classify (indexed_rec_mvp _ _ _ _ _ _ h1).
  destruct (mvp_uniform_rec C uv n ics d t) as [[]|]; [reflexivity|].
  destruct t as [| | | | |na s1 s2 X B| | | | | | | | | | | | | literal_family literal_payload ]; try reflexivity.
  destruct (Sort.is_propositional s2); [reflexivity|]. rewrite (indexed_rec_mvp _ _ _ _ _ _ h2).
  destruct (mvp_uniform_rec C uv n ics (S d) B) as [[]|]; reflexivity.
Qed.

Lemma indexed_rec_canonical kn sel uv n d j idx : sel j = true ->
  indexed_rec kn sel uv n d (tInd (mkInd kn j) uv (mvp_params_at n d ++ idx)) = Some (j, idx).
Proof.
  intros hs. cbn. rewrite !eqb_refl hs rels_eqb_eq params_at_rels.
  have hl : #|mvp_params_at n d| = n by rewrite /mvp_params_at length_map length_seq.
  rewrite firstn_app_left //. have -> : skipn n (mvp_params_at n d ++ idx) = idx by rewrite -{1}hl skipn_all_app. rewrite eqb_refl. reflexivity.
Qed.

Lemma iclassify_canonical kn sel uv n d j idx : sel j = true ->
  classify_ifield kn sel uv n d (tInd (mkInd kn j) uv (mvp_params_at n d ++ idx)) = ik_rec j idx.
Proof. intros hs. by rewrite /classify_ifield indexed_rec_canonical. Qed.

Lemma iclassify_canonical_pi kn sel uv n d j na s1 s2 X idx : sel j = true -> Sort.is_propositional s2 = false ->
  classify_ifield kn sel uv n d (tProd na s1 s2 X (tInd (mkInd kn j) uv (mvp_params_at n (S d) ++ idx))) =
  ik_pi na s1 s2 X j idx.
Proof. intros hs hp. rewrite /classify_ifield indexed_rec_canonical //=. by rewrite hp. Qed.

Lemma ispine_rec_none target o sel uv n d t :
  mvp_spine_below target o t = true -> (forall j, sel j = true -> o <= j) ->
  indexed_rec target sel uv n d t = None.
Proof.
  intros spine hsel. destruct t; try reflexivity. cbn in spine |- *.
  destruct (eqb_spec (inductive_mind ind) target) as [e|]; cbn; [|reflexivity].
  destruct (sel (inductive_ind ind)) eqn:es; cbn; [|reflexivity].
  apply hsel in es. cbn in spine. apply Nat.ltb_lt in spine. lia.
Qed.

Lemma iclassify_spine_fixed target o sel uv n d t :
  mvp_spine_below target o t = true -> (forall j, sel j = true -> o <= j) ->
  classify_ifield target sel uv n d t = ik_fixed.
Proof.
  intros spine hsel. unfold classify_ifield. rewrite (ispine_rec_none target o) //.
  destruct t as [| | | | |na s1 s2 X B| | | | | | | | | | | | | literal_family literal_payload ]; try reflexivity. destruct (Sort.is_propositional s2); [reflexivity|].
  rewrite (ispine_rec_none target o) //.
Qed.

Fixpoint mvp_icontainer_fields_ok (C target : kername) (w n : nat) (uv : Instance.t) (ics : list nat) (q : nat)
  (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => wfm (fun _ => true) (q + n) d.(decl_type) && no_ind_occ target d.(decl_type) &&
      mvp_spine_below C w d.(decl_type) && mvp_countb C uv n ics q d.(decl_type) &&
      mvp_icontainer_fields_ok C target w n uv ics (S q) T
  end.

Section IOccurrence.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (k : mvp_key) (cmd : mutual_inductive_body).
(* Run 30 (S2): the certificate is the one of the compiler without lifted
   reference fields. *)
Context (hssw : NestedMvpIContainer.mvp_ssw = false).
Let o := #|md.(ind_bodies)|.
Let mt := mvp_compile Σ kn target md.
Let u := mvp_instance md.
Let Cn := k.1.1.
Let w := #|cmd.(ind_bodies)|.
Let base := mvp_base Σ kn target md k.
Let uv := abstract_instance cmd.(ind_universes).
Let ics := mvp_icounts cmd.
Let copies := mvp_copy_indices Σ kn target md k cmd.

Context (hargs : forallb (mvp_spine_below target o) k.2).
(* G6b (v1 gate): the key carries no captures. *)
Context (hcaps : mvp_key_caps Σ kn target md k = []).

Lemma mvp_icapfree_sorts_ok : mvp_cap_sorts_okb (mvp_key_caps Σ kn target md k) k.1.2 cmd = true.
Proof. rewrite hcaps. apply mvp_cap_sorts_okb_nil. Qed.

Lemma mvp_icapfree_key_sort s : mvp_key_sort Σ kn target md k cmd s = s.
Proof. exact (mvp_key_sort_id _ _ _ _ _ _ _ mvp_icapfree_sorts_ok). Qed.

Lemma mvp_copy_ifield_certb q tc :
  (forall t', mvp_beta target (subst (List.rev k.2) q tc@[k.1.2]) = Some t' ->
     mvp_beta_okb (mvp_wf 0) (fun _ _ => false) [] (subst (List.rev k.2) q tc@[k.1.2]) = true /\
     mvp_spine_below target o t' = true) ->
  wfm (fun _ => true) (q + cmd.(ind_npars)) tc -> no_ind_occ target tc ->
  mvp_spine_below Cn w tc -> mvp_countb Cn uv cmd.(ind_npars) ics q tc ->
  nested_ifield_certb Cn cmd (fun _ => true) target mt (mvp_target_selection md) copies k.2 k.1.2 q tc
    (nested_field_target target u o (mvp_copy_field Σ kn target md Cn cmd k q tc)) = true.
Proof.
  intros hbg hw hno hsp hcnt. unfold nested_ifield_certb. move: hcnt. rewrite /uv /ics => hcnt.
  rewrite (classify_ifield_mvp _ _ _ (mvp_icounts cmd)) //. rewrite /mvp_copy_field hcaps /mvp_copy_field_m.
  rewrite (mvp_compile_npars Σ kn target md).
  have selj : forall j, mvp_target_selection md j = true -> o <= j.
  { intros j. unfold mvp_target_selection. now move/Nat.leb_le. }
  have copy : forall b, b < w -> nth_error copies b = Some (o + (base + b)).
  { intros b hb. rewrite /copies /mvp_copy_indices nth_error_map nth_error_seq. rewrite /w in hb.
    destruct (Nat.ltb_spec b #|ind_bodies cmd|); [|lia]. cbn. f_equal. rewrite /o /base. lia. }
  destruct (mvp_classify Cn (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc) eqn:ec; cbn [to_ik].
  - apply mvp_classify_rec in ec as [-> _]. cbn in hsp. rewrite eqb_refl in hsp. cbn in hsp.
    apply Nat.ltb_lt in hsp. cbn [nested_field_target].
    rewrite (iclassify_canonical target) /mvp_target_selection; [apply/Nat.leb_le; lia|].
    rewrite (copy b hsp) eqb_refl /= /nested_idx_certb eqb_refl andb_true_r.
    move: hw => /= /forallb_forall hw. apply forallb_forall. intros x hx. apply hw. apply in_or_app. now right.
  - destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ ec) as [-> [hp _]]. cbn in hsp. rewrite eqb_refl in hsp.
    cbn in hsp. apply Nat.ltb_lt in hsp. cbn [nested_field_target]. rewrite mvp_icapfree_key_sort.
    rewrite (iclassify_canonical_pi target) /mvp_target_selection //; [apply/Nat.leb_le; lia|by destruct s2; try discriminate|].
    rewrite (copy b hsp) !eqb_refl /=. cbn in hw. move/andP: hw=> [hX hB]. rewrite hX /nested_idx_certb eqb_refl /= andb_true_r.
    move: hB => /forallb_forall hB. apply forallb_forall. intros x hx. apply hB. apply in_or_app. now right.
  - rewrite hssw mvp_fix_red_b_false /mvp_fix_red /mvp_ftcert hft. destruct (mvp_beta target (subst (List.rev k.2) q tc@[k.1.2])) as [t'|] eqn:eb.
    + destruct (hbg t' eq_refl) as [hok hsp']. rewrite ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target.
      rewrite (iclassify_spine_fixed target o) //.
      rewrite hw /nested_spec_term hok eb eqb_refl /=. apply orb_true_r.
    + rewrite ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target.
      rewrite (iclassify_spine_fixed target o) //.
      { apply mvp_spine_below_subst; [now rewrite forallb_rev|].
        by rewrite PCUICNestedPositivitySyntax.PCUICPositivityPreservation.no_ind_occ_subst_instance. }
      now rewrite hw eqb_refl.
Qed.

Lemma mvp_copy_ifields_certb q T result ic seen :
  mvp_beta_fieldsb None Σ target md mvp_beta_noalt None 0 [] k cmd seen q T ->
  mvp_icontainer_fields_ok Cn target w cmd.(ind_npars) uv ics q T ->
  nested_idx_certb cmd k.2 k.1.2 (q + #|T|) ic (skipn (mvp_npars md) (result (q + #|T|))) ->
  nested_ifields_certb Cn cmd (fun _ => true) target mt (mvp_target_selection md) copies k.2 k.1.2 q T
    (nested_constructor_fields target u o (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q (mvp_inst_sorts k.1.2 T) result))
    ic (skipn #|mvp_params md| (nested_constructor_result (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q (mvp_inst_sorts k.1.2 T) result))) = true.
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rewrite /mvp_params List.length_rev length_map.
  induction T as [|d T IH] in q, seen |- *; cbn [mvp_icontainer_fields_ok mvp_beta_fieldsb length].
  - intros _ _. rewrite Nat.add_0_r hpl. exact.
  - move=> /andP [/andP [hbf _] hbT] /andP [/andP [/andP [/andP [hw hno] hsp] hcnt] hT] hidx.
    cbn [mvp_inst_sorts map mvp_fields nested_constructor_fields nested_ifields_certb decl_type nested_constructor_result].
    change (map _ T) with (mvp_inst_sorts k.1.2 T).
    rewrite mvp_copy_ifield_certb //.
    { intros t' eb. destruct (mvp_beta_fieldb_some_old None Σ target md 0 [] k q d t' hbf eb) as [hok hred].
      split; [exact hok|exact (mvp_beta_redb_spine None Σ target md _ _ _ hred)]. }
    apply (IH _ _ hbT); [exact hT|]. move: hidx. have -> : q + S #|T| = S q + #|T| by lia. exact.
Qed.

(** Per container: the fields are well formed, target free, spine bounded
    and counted; the result indices are well formed. *)
Definition mvp_icontainer_ok : bool :=
  forallb (fun bc => forallb (fun c => mvp_icontainer_fields_ok Cn target w cmd.(ind_npars) uv ics 0 (List.rev c.(cstr_args)) &&
    forallb (wfm (fun _ => true) (#|c.(cstr_args)| + cmd.(ind_npars))) c.(cstr_indices))
    bc.(ind_ctors)) cmd.(ind_bodies).

Context (hin : In k (mvp_keys Σ kn target md)) (hc : mvp_container Σ k = Some cmd) (hok : mvp_icontainer_ok)
  (hbk : mvp_beta_key_okb None Σ target md mvp_beta_noalt None 0 [] k cmd).

Lemma mvp_compile_icopy_certb :
  nested_icopy_certb Cn cmd (fun _ => true) target mt (mvp_target_selection md) copies k.2 k.1.2 = true.
Proof.
  unfold nested_icopy_certb.
  enough (forall b0 bs, b0 + #|bs| = w -> skipn b0 cmd.(ind_bodies) = bs ->
    nested_icopies_certb Cn cmd (fun _ => true) target mt (mvp_target_selection md) copies k.2 k.1.2 b0
      (map (fun b => o + base + b) (seq b0 #|bs|)) = true) as H.
  { exact (H 0 cmd.(ind_bodies) eq_refl eq_refl). }
  intros b0 bs. induction bs as [|bc bs IH] in b0 |- *; intros hl hs; [reflexivity|].
  cbn [length seq map nested_icopies_certb]. rewrite (IH (S b0)); [cbn in hl; lia| |].
  { have -> : S b0 = b0 + 1 by lia. rewrite -(skipn_skipn 1 b0) hs. reflexivity. }
  rewrite andb_true_r /nested_ibody_certb /mvp_target_selection.
  have hb : nth_error cmd.(ind_bodies) b0 = Some bc.
  { rewrite -(Nat.add_0_r b0) -nth_error_skipn hs. reflexivity. }
  have -> : o + base + b0 = o + (base + b0) by lia.
  rewrite hb (mvp_compile_body Σ kn target md k cmd b0 bc hin hc hb).
  have -> : (o <=? o + (base + b0)) = true by apply Nat.leb_le; lia.
  cbn [andb ind_ctors nested_declaration_body mvp_copy_body nbv_constructors].
  have hbf : forall c, In c bc.(ind_ctors) -> mvp_beta_fieldsb None Σ target md mvp_beta_noalt None 0 [] k cmd false 0 (List.rev c.(cstr_args)).
  { intros c hc'. move: hbk => /andP [hb1 _]. exact (proj1 (mvp_ctors_allb_spec cmd _) hb1 bc c (nth_error_In _ _ hb) hc'). }
  move: hbf.
  move: hok => /forallb_forall /(_ bc (nth_error_In _ _ hb)).
  induction bc.(ind_ctors) as [|c cs IHc]; [reflexivity|]. cbn [forallb map nested_ictors_certb].
  move=> /andP [/andP [hf hci] hcs] hbf. rewrite IHc //; [intros c' hc'; apply hbf; now right|]. rewrite andb_true_r.
  cbn [nested_declaration_constructor mvp_copy_constructor cstr_args cstr_indices fst snd].
  have hnu : mvp_fields_noupb target k 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args))) = true.
  { rewrite mvp_fields_noupb_inst. eapply mvp_beta_fieldsb_closed_noup. exact (hbf c (or_introl eq_refl)). }
  rewrite (mvp_copy_sorts_id _ _ _ _ _ _ _ _ _ hssw mvp_icapfree_sorts_ok hnu) ?mvp_icapfree_key_sort.
  rewrite hcaps. cbn [nested_parameters_prepend length].
  rewrite mvp_inst_sorts_rev'.
  rewrite List.rev_involutive.
  have e := mvp_copy_ifields_certb 0 _ (fun q => mvp_params_at (mvp_npars md) q ++ mvp_copy_cindices k c q) (cstr_indices c) false (hbf c (or_introl eq_refl)) hf.
  rewrite mvp_originals_length. apply e.
  have hpl : #|mvp_params_at (mvp_npars md) #|cstr_args c| | = mvp_npars md by rewrite /mvp_params_at length_map length_seq.
  rewrite List.length_rev /= -{1}hpl skipn_all_app.
  rewrite /nested_idx_certb hci /=. apply eqb_refl.
Qed.

End IOccurrence.

(** The indexed per-key check and its certificate. *)
Definition mvp_ikey_certb Σ (target : kername) md (k : mvp_key) : bool :=
  match mvp_container Σ k with
  | Some cmd => forallb (mvp_spine_below target #|md.(ind_bodies)|) k.2 && mvp_icontainer_ok target k cmd
  | None => false
  end.

Definition mvp_ioccurrences_okb Σ kn target md : bool :=
  forallb (mvp_ikey_certb Σ target md) (mvp_keys Σ kn target md).

Theorem mvp_compile_icopies_certb Σ kn target md : NestedMvpIContainer.mvp_cx = false ->
  NestedMvpIContainer.mvp_ssw = false -> mvp_ioccurrences_okb Σ kn target md ->
  mvp_copy_okb Σ kn target md -> mvp_deps_okb Σ kn target md ->
  forall k, In k (mvp_keys Σ kn target md) ->
  exists cmd, mvp_container Σ k = Some cmd /\
    nested_icopy_certb k.1.1 cmd (fun _ => true) target (mvp_compile Σ kn target md)
      (mvp_target_selection md) (mvp_copy_indices Σ kn target md k cmd) k.2 k.1.2 = true.
Proof.
  intros hcx hssw hok hcopy hdeps k hk. move: hok => /forallb_forall /(_ k hk). rewrite /mvp_ikey_certb.
  destruct (mvp_container Σ k) as [cmd|] eqn:hc; [|discriminate]. move/andP=> [hargs hcok].
  exists cmd. split; [reflexivity|].
  destruct (proj1 (proj1 (mvp_copy_okb_spec Σ kn target md) hcopy) k cmd hk hc) as (_ & _ & _ & _ & _ & _ & hbk).
  have hcaps := mvp_copy_okb_key_caps_nil Σ kn target md k cmd hcx hcopy hdeps hk hc.
  exact (mvp_compile_icopy_certb Σ kn target md k cmd hssw hargs hcaps hk hc hcok hbk).
Qed.
(** The indexed check splits into the old occurrence certificate (derived
    from typing, [mvp_occurrences_okb_typed]) and the count / result index
    check below, which is decided on the syntax. *)
Fixpoint mvp_fields_countb (C : kername) (n : nat) (uv : Instance.t) (ics : list nat) (q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => mvp_countb C uv n ics q d.(decl_type) && mvp_fields_countb C n uv ics (S q) T
  end.

Definition mvp_container_countb (C : kername) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    mvp_fields_countb C cmd.(ind_npars) (abstract_instance cmd.(ind_universes)) (mvp_icounts cmd) 0 (List.rev c.(cstr_args)) &&
    forallb (wfm (fun _ => true) (#|c.(cstr_args)| + cmd.(ind_npars))) c.(cstr_indices))
    bc.(ind_ctors)) cmd.(ind_bodies).

Definition mvp_counts_okb Σ kn target md : bool :=
  forallb (fun k => match mvp_container Σ k with Some cmd => mvp_container_countb k.1.1 cmd | None => false end)
    (mvp_keys Σ kn target md).

Lemma mvp_icontainer_fields_ok_of C target w n uv ics q T :
  mvp_container_fields_ok C target w n q T -> mvp_fields_countb C n uv ics q T ->
  mvp_icontainer_fields_ok C target w n uv ics q T.
Proof.
  induction T as [|d T IH] in q |- *; cbn; [reflexivity|].
  move=> /andP [/andP [/andP [h1 h2] h3] h4] /andP [h5 h6]. by rewrite h1 h2 h3 h5 IH.
Qed.

Lemma mvp_ioccurrences_okb_of Σ kn target md :
  mvp_occurrences_okb Σ kn target md -> mvp_counts_okb Σ kn target md -> mvp_ioccurrences_okb Σ kn target md.
Proof.
  move=> /forallb_forall h1 /forallb_forall h2. apply forallb_forall. intros k hk.
  move: (h1 k hk) (h2 k hk). rewrite /mvp_key_certb /mvp_ikey_certb.
  destruct (mvp_container Σ k) as [cmd|]; [|discriminate].
  move=> /andP [-> hok] hcnt /=.
  move: hok hcnt. rewrite /mvp_container_ok /mvp_container_countb /mvp_icontainer_ok.
  move=> /forallb_forall hok /forallb_forall hcnt. apply forallb_forall. intros bc hbc.
  move: (hok bc hbc) (hcnt bc hbc) => /forallb_forall hok' /forallb_forall hcnt'.
  apply forallb_forall. intros c hc. move: (hok' c hc) (hcnt' c hc) => hf /andP [hfc ->].
  by rewrite (mvp_icontainer_fields_ok_of _ _ _ _ _ _ _ _ hf hfc).
Qed.

End WithOrc1.
End ModelNestedMvpCorr.
