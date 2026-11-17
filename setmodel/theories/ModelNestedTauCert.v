(* Distributed under the terms of the MIT license. *)
(** * The MVP compiler satisfies the copy certificate with captures
      (milestone G6b, S1)

    For every occurrence [k] of a source compiled by
    [NestedMvpCompile.mvp_compile], the copies of the container bodies
    satisfy the certificate [tau_icopies_certb] of [ModelNestedTauCorr.v],
    with the captures [mvp_key_caps k] of the key
    ([tau_compile_icopies_certb]).  This is the capture counterpart of
    [ModelNestedMvpCorr.mvp_compile_icopy_certb].

    The premises are decidable: the per-container check
    [mvp_icontainer_ok] (scoping, spine, counts), the target freeness of
    the container fields and result indices ([tau_container_freeb]), the
    β-field check [mvp_beta_key_okb] of the capture gate and the absence
    of function fields into the compiled block ([tau_nopib], which excludes
    the function fields of the container).

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer NestedMvpILead ModelNestedMvpCorr.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr ModelNestedTauSource ModelNestedTauNewInd.
From MetaRocq.SafeChecker Require PCUICNestedPositivitySyntax.
Set Default Goal Selector "!".

Module ModelNestedTauCert (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauNewInd.ModelNestedTauNewInd Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import TauNewInd.

Module TauCert.

(** The container fields (from depth [q]) and the result indices of a
    constructor do not mention the target. *)
Fixpoint tau_cfields_freeb (tg : kername) (n q : nat) (T : context) : bool :=
  match T with
  | [] => true
  | d :: T => tau_free tg (q + n) d.(decl_type) && tau_cfields_freeb tg n (S q) T
  end.
Definition tau_container_freeb (tg : kername) (cmd : mutual_inductive_body) : bool :=
  forallb (fun bc => forallb (fun c =>
    tau_cfields_freeb tg cmd.(ind_npars) 0 (List.rev c.(cstr_args)) &&
    forallb (tau_free tg (#|c.(cstr_args)| + cmd.(ind_npars))) c.(cstr_indices))
    bc.(ind_ctors)) cmd.(ind_bodies).

Lemma prepend_fields target u o bs view :
  nested_constructor_fields target u o (nested_parameters_prepend bs view) =
  map nested_binder_decl bs ++ nested_constructor_fields target u o view.
Proof.
  induction bs as [|b bs IH]; cbn [nested_parameters_prepend nested_constructor_fields map app]; [reflexivity|].
  rw IH. reflexivity.
Qed.

Lemma prepend_result bs view :
  nested_constructor_result (nested_parameters_prepend bs view) = nested_constructor_result view.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity|exact IH]. Qed.

Lemma mvp_fields_length target u o field q T result :
  #|nested_constructor_fields target u o (mvp_fields field q T result)| = #|T|.
Proof.
  induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. by rw IH.
Qed.

Lemma tau_nopi_fieldsb_app kn sel uv n q A B :
  tau_nopi_fieldsb kn sel uv n q (A ++ B) =
  tau_nopi_fieldsb kn sel uv n q A && tau_nopi_fieldsb kn sel uv n (q + #|A|) B.
Proof.
  induction A as [|a A IH] in q |- *.
  - by rw /= Nat.add_0_r.
  - rw /= (IH (S q)) -andb_assoc. by have -> : S q + #|A| = q + S #|A| by lia.
Qed.

Section Cert.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body)
  (k : mvp_key) (cmd : mutual_inductive_body).
(** Run 16: the table entries replay (vacuous at the empty table).  Run 17
    (M3a): the per-field form [mvp_tbl_fok], whose per-field instances the
    lemmas below take as hypotheses. *)
Let o := #|md.(ind_bodies)|.
Let mt := mvp_compile Σ kn target md.
Let u := mvp_instance md.
Let Cn := k.1.1.
Let w := #|cmd.(ind_bodies)|.
Let base := mvp_base Σ kn target md k.
Let uv := abstract_instance cmd.(ind_universes).
Let uvt := abstract_instance mt.(ind_universes).
Let ics := mvp_icounts cmd.
Let copies := mvp_copy_indices Σ kn target md k cmd.
Let caps := mvp_key_caps Σ kn target md k.
Let m := #|caps|.
Let capTs := map nb_type caps.
Let ue := mvp_key_ue Σ kn k cmd target md.
Let alt := mvp_beta_alt ue Σ target md kn caps k cmd.

Lemma tau_copy_nth b : b < w -> nth_error copies b = Some (o + (base + b)).
Proof.
  intros hb. rw /copies /mvp_copy_indices nth_error_map nth_error_seq. rw /w in hb.
  destruct (Nat.ltb_spec b #|ind_bodies cmd|); [|lia]. cbn. f_equal. rw /o /base. lia.
Qed.

Lemma tau_copy_ifield_certb fd q tc :
  (forall t', mvp_beta target (subst (List.rev k.2) q tc@[k.1.2]) = Some t' ->
     mvp_beta_okb (mvp_wfu 0) (mvp_beta_xokw ue Σ (fd ++ List.rev capTs) (subst (List.rev k.2) q tc@[k.1.2]))
       (fd ++ List.rev capTs) (subst (List.rev k.2) q tc@[k.1.2]) = true) ->
  mvp_tbl_fieldb Σ target md (fd ++ mvp_cap_doms caps) (subst (List.rev k.2) q tc@[k.1.2]) ->
  tau_free target (q + cmd.(ind_npars)) tc ->
  mvp_spine_below Cn w tc -> mvp_countb Cn uv cmd.(ind_npars) ics q tc ->
  match classify_ifield target xpredT uvt mt.(ind_npars) (q + m)
          (nested_field_target target u o (mvp_copy_field Σ kn target md Cn cmd k q tc)) with
  | ik_pi _ _ _ _ _ _ => false
  | _ => true
  end ->
  tau_ifield_certb target mt Cn cmd xpredT k.1.2 copies m k.2 capTs (mvp_beta_xokw ue Σ) (mvp_nokdb Σ target md) fd q tc
    (nested_field_target target u o (mvp_copy_field Σ kn target md Cn cmd k q tc)) = true.
Proof.
  intros hbg htf hw hsp hcnt hnp. unfold tau_ifield_certb. move: hcnt. rw /uv /ics => hcnt.
  rw (classify_ifield_mvp _ _ _ (mvp_icounts cmd)) //. move: hnp. rw /mvp_copy_field /mvp_copy_field_m.
  rw (mvp_compile_npars Σ kn target md).
  destruct (mvp_classify Cn (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc) eqn:ec; cbn [to_ik].
  - intros _. apply mvp_classify_rec in ec as [-> _]. cbn in hsp. rw eqb_refl in hsp. cbn in hsp.
    apply Nat.ltb_lt in hsp. cbn [nested_field_target].
    have -> : #|mvp_key_caps Σ kn target md k| + q = q + m by rw /m /caps; lia.
    rw (iclassify_canonical target) //.
    rw (tau_copy_nth b hsp) eqb_refl /= /tau_idx_certb /tau_spec eqb_refl andb_true_r.
    move: hw. rw /tau_free /=. move=> /andP [_ /forallb_forall hw]. apply forallb_forall. intros x hx. apply hw.
    apply in_or_app. now right.
  - destruct (mvp_classify_pi _ _ _ _ _ _ _ _ _ _ _ _ ec) as [-> [hp _]]. cbn [nested_field_target].
    have -> : #|mvp_key_caps Σ kn target md k| + S q = S (q + m) by rw /m /caps; lia.
    rw (iclassify_canonical_pi target) //. rewrite /mvp_key_sort mvp_cap_sort_propositional. by destruct s2; try discriminate.
  - intros _.
    destruct (mvp_s2b target NestedMvpIContainer.mvp_ssw (subst (List.rev k.2) q tc@[k.1.2])) eqn:es2.
    { (* Run 30 (S2): the copy field is the lifted reference without its lifts *)
      rw (mvp_fix_red_b_s2 Σ target NestedMvpIContainer.mvp_ssw _ es2). rw hw /=.
      rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec. rw eqb_refl. by rewrite !orb_true_r. }
    rw (mvp_fix_red_b_nos2 Σ target NestedMvpIContainer.mvp_ssw _ es2).
    rw /mvp_fix_red. rw hw /=. destruct (mvp_beta target (subst (List.rev k.2) q tc@[k.1.2])) as [t'|] eqn:eb.
    + rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec (hbg t' eq_refl) eb eqb_refl /=.
      by rewrite orb_true_r.
    + destruct (mvp_ftcert _) as [c|] eqn:ec'; [destruct (NestedMvpNorm.mvp_nred (nfl := NestedMvpCompile.mvp_ft_nfl) _ c _) as [t'|] eqn:er|].
      * rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec.
        move: htf. rewrite /mvp_tbl_fieldb eb ec' er => htf.
        by rewrite htf !orb_true_r.
      * rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec. now rw eqb_refl.
      * rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec. now rw eqb_refl.
Qed.


Lemma tau_copy_ifields_certb fd q T result ic seen :
  mvp_beta_fieldsb_w ue Σ target md alt (Some fd) m (mvp_cap_doms caps) k cmd seen q T ->
  mvp_tbl_fieldsb Σ target md k (mvp_cap_doms caps) fd q T ->
  mvp_icontainer_fields_ok Cn target w cmd.(ind_npars) uv ics q T ->
  tau_cfields_freeb target cmd.(ind_npars) q T ->
  tau_nopi_fieldsb target xpredT uvt mt.(ind_npars) (q + m)
    (nested_constructor_fields target u o (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q (mvp_copy_sorts Σ kn target md Cn cmd k q (mvp_inst_sorts k.1.2 T)) result)) ->
  tau_idx_certb target cmd k.1.2 m k.2 (q + #|T|) ic (skipn (mvp_npars md) (result (q + #|T|))) ->
  tau_ifields_certb target mt Cn cmd xpredT k.1.2 copies m k.2 capTs (mvp_beta_xokw ue Σ) (mvp_nokdb Σ target md) fd q T
    (nested_constructor_fields target u o (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q (mvp_copy_sorts Σ kn target md Cn cmd k q (mvp_inst_sorts k.1.2 T)) result))
    ic (skipn #|mvp_params md| (nested_constructor_result (mvp_fields (mvp_copy_field Σ kn target md Cn cmd k) q (mvp_copy_sorts Σ kn target md Cn cmd k q (mvp_inst_sorts k.1.2 T)) result))) = true.
Proof.
  have hpl : #|mvp_params md| = mvp_npars md by rw /mvp_params List.length_rev length_map.
  induction T as [|d T IH] in fd, q, seen |- *; cbn [mvp_icontainer_fields_ok mvp_beta_fieldsb_w mvp_tbl_fieldsb tau_cfields_freeb length].
  - intros _ _ _ _ _. rw Nat.add_0_r hpl. exact.
  - move=> /andP [/andP [hbf _] hbT] /andP [htf htT] /andP [/andP [/andP [/andP [hw hno] hsp] hcnt] hT] /andP [hfr hfT].
    cbn [mvp_inst_sorts map mvp_copy_sorts mvp_set_sort mvp_fields nested_constructor_fields tau_ifields_certb tau_nopi_fieldsb decl_type nested_constructor_result].
    change (map _ T) with (mvp_inst_sorts k.1.2 T).
    move=> /andP [hnp hnT] hidx.
    rw tau_copy_ifield_certb //.
    { intros t' eb. exact (mvp_beta_okb_aok_mono _ _ _ _ (fun A hA => mvp_wfu_of_wfc 0 A (mvp_beta_aok_wfc (Some fd) A hA)) _
        (proj1 (mvp_beta_fieldb_w_some ue Σ target md alt (Some fd) m (mvp_cap_doms caps) k q d t' hbf eb))). }
    apply (IH (mvp_beta_fdom target k q d :: fd) _ _ hbT htT); [exact hT|exact hfT|exact hnT|]. move: hidx. have -> : q + S #|T| = S q + #|T| by lia. exact.
Qed.

Context (htbl : mvp_tbl_fok Σ target md kn).
Context (hin : In k (mvp_keys Σ kn target md)) (hc : mvp_container Σ k = Some cmd)
  (hok : mvp_icontainer_ok target k cmd) (hfree : tau_container_freeb target cmd)
  {yx : bool} (hbk : mvp_beta_key_okb_wy ue Σ target md yx alt (Some []) m (mvp_cap_doms caps) k cmd)
  (nopi : tau_nopib target mt xpredT).

Lemma tau_compile_ictor_certb b bc c : nth_error cmd.(ind_bodies) b = Some bc -> In c bc.(ind_ctors) ->
  tau_ictor_certb target mt Cn cmd xpredT k.1.2 copies m k.2 capTs (mvp_beta_xokw ue Σ) (mvp_nokdb Σ target md) c
    (nested_declaration_constructor target u #|mvp_originals Σ kn target md| (mvp_params md) (o + (base + b))
       (mvp_key_sort Σ kn target md k cmd (subst_instance k.1.2 bc.(ind_sort))) (mvp_copy_constructor Σ kn target md Cn cmd k c)) = true.
Proof.
  intros hb hcc.
  have hbt := mvp_compile_body (ft:=ft) (hxf:=hxf) Σ kn target md k cmd b bc hin hc hb.
  have hbf : mvp_beta_fieldsb_w ue Σ target md alt (Some []) m (mvp_cap_doms caps) k cmd false 0 (List.rev c.(cstr_args)).
  { move: hbk => /andP [hb1 _]. exact (proj1 (mvp_ctors_allb_spec cmd _) hb1 bc c (nth_error_In _ _ hb) hcc). }
  have htf : mvp_tbl_fieldsb Σ target md k (mvp_cap_doms caps) [] 0 (List.rev c.(cstr_args)).
  { exact (proj1 (mvp_ctors_allb_spec cmd _) (mvp_tbl_fok_key Σ target md kn k cmd htbl hin hc) bc c (nth_error_In _ _ hb) hcc). }
  move: hok => /forallb_forall /(_ bc (nth_error_In _ _ hb)) /forallb_forall /(_ c hcc) /andP [hf hci].
  move: hfree => /forallb_forall /(_ bc (nth_error_In _ _ hb)) /forallb_forall /(_ c hcc) /andP [hff hfi].
  have hnp : tau_nopi_fieldsb target xpredT uvt mt.(ind_npars) 0
    (List.rev (cstr_args (nested_declaration_constructor target u #|mvp_originals Σ kn target md| (mvp_params md) (o + (base + b))
       (mvp_key_sort Σ kn target md k cmd (subst_instance k.1.2 bc.(ind_sort))) (mvp_copy_constructor Σ kn target md Cn cmd k c)))).
  { move: nopi => /forallb_forall /(_ _ (nth_error_In _ _ hbt)).
    cbn [ind_ctors nested_declaration_body mvp_copy_body nbv_constructors nbv_sort].
    move=> /forallb_forall h. apply h. apply in_map. apply in_map. exact hcc. }
  move: hnp. unfold tau_ictor_certb.
  cbn [nested_declaration_constructor mvp_copy_constructor cstr_args cstr_indices fst snd].
  rw !List.rev_involutive prepend_fields prepend_result mvp_originals_length.
  rw mvp_inst_sorts_rev'.
  have hml : #|map nested_binder_decl caps| = m by rw length_map.
  rw tau_nopi_fieldsb_app hml. move=> /andP [_ hnp].
  rw firstn_app hml Nat.sub_diag firstn_all2; [by rw hml|]. rw /= app_nil_r map_map /= eqb_refl /=.
  rw List.length_rev length_app hml mvp_fields_length mvp_copy_sorts_length /mvp_inst_sorts length_map List.length_rev eqb_refl /=.
  have hsk : forall X : context, skipn m (map nested_binder_decl caps ++ X) = X by intros X; rw -hml skipn_all_app.
  rw hsk.
  apply (tau_copy_ifields_certb [] 0 _ (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q) (cstr_indices c) false hbf htf hf hff hnp).
  have hpl : #|mvp_params_at (mvp_npars md) (m + #|List.rev (cstr_args c)|)| = mvp_npars md by rw /mvp_params_at length_map length_seq.
  rw /= -{1}hpl skipn_all_app.
  rw /tau_idx_certb List.length_rev hfi /= /mvp_copy_cindices /tau_spec. apply eqb_refl.
Qed.

Theorem tau_compile_icopies_certb :
  tau_icopies_certb target mt Cn cmd xpredT k.1.2 copies m k.2 capTs (mvp_beta_xokw ue Σ) (mvp_nokdb Σ target md) = true.
Proof.
  unfold tau_icopies_certb. apply forallb_forall. intros b hb. apply in_seq in hb as [_ hb]. cbn in hb.
  have hbw : b < w by move: hb; rw /copies /mvp_copy_indices length_map length_seq.
  rw (tau_copy_nth b hbw) /=.
  destruct (nth_error cmd.(ind_bodies) b) as [bc|] eqn:hbc; [|apply nth_error_None in hbc; rw /w in hbw; lia].
  rw (mvp_compile_body Σ kn target md k cmd b bc hin hc hbc).
  cbn [ind_ctors nested_declaration_body mvp_copy_body nbv_constructors nbv_sort].
  have hall : forall c, In c bc.(ind_ctors) -> In c bc.(ind_ctors) by exact.
  move: hall. generalize bc.(ind_ctors) at 1 3 4 as cs.
  induction cs as [|c cs IHc]; intros hall; [reflexivity|]. cbn [map tau_ictors_certb].
  rw (tau_compile_ictor_certb b bc c hbc (hall c (or_introl eq_refl))) /=.
  apply IHc. intros c' hc'. apply hall. now right.
Qed.

End Cert.
End TauCert.
End ModelNestedTauCert.
