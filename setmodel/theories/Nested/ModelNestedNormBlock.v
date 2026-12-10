(* Distributed under the terms of the MIT license. *)
(** * Transport of a block's model along a normalization of its fields
    (item 3, option N-B, part (iv))

    Two blocks [md] and [md'] at the same name [kn] that differ only in the
    TYPES of their constructor arguments, the types denoting the same sets
    at every environment the telescope's earlier values reach ([teqv]), have
    the same model: a realized model of [(kn, md') :: rest] is one of
    [(kn, md) :: rest], at the same interpretation.  The only syntactic
    reading of a field the model makes is the recognition of recursive
    arguments ([rec_ih], [ni_recarg]); so a field whose type changes must not
    be one in [md] ([nb_nonrec]).

    This is what the normalizing gate arm uses: [md'] is the block whose
    fields are the certified reducts of the fields of [md]. *)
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
From MetaRocq.SetModel Require Import SetTheory.
From MetaRocq.SetModel Require Import NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import NestedMutualSyntax.
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauNewInd.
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
    rw (iclassify_canonical_pi target) //. rw /mvp_key_sort mvp_cap_sort_propositional. by destruct s2; try discriminate.
  - intros _.
    destruct (mvp_s2b target NestedMvpIContainer.mvp_ssw (subst (List.rev k.2) q tc@[k.1.2])) eqn:es2.
    { (* Run 30 (S2): the copy field is the lifted reference without its lifts *)
      rw (mvp_fix_red_b_s2 Σ target NestedMvpIContainer.mvp_ssw _ es2). rw hw /=.
      rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec. rw eqb_refl. by rw !orb_true_r. }
    rw (mvp_fix_red_b_nos2 Σ target NestedMvpIContainer.mvp_ssw _ es2).
    rw /mvp_fix_red. rw hw /=. destruct (mvp_beta target (subst (List.rev k.2) q tc@[k.1.2])) as [t'|] eqn:eb.
    + rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec (hbg t' eq_refl) eb eqb_refl /=.
      by rw orb_true_r.
    + destruct (mvp_ftcert _) as [c|] eqn:ec'; [destruct (NestedMvpNorm.mvp_nred (nfl := NestedMvpCompile.mvp_ft_nfl) _ c _) as [t'|] eqn:er|].
      * rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec.
        move: htf. rw /mvp_tbl_fieldb eb ec' er => htf.
        by rw htf !orb_true_r.
      * rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec. now rw eqb_refl.
      * rw ?mvp_view_c_target ?mvp_view_c_target_o mvp_view_of_term_target /tau_spec. now rw eqb_refl.
Qed.


Lemma tau_copy_ifields_certb (lt : nat -> context_decl -> bool) fd q T result ic seen :
  mvp_beta_fieldsb_wl ue Σ target md lt alt (Some fd) m (mvp_cap_doms caps) k seen q T ->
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
  induction T as [|d T IH] in fd, q, seen |- *; cbn [mvp_icontainer_fields_ok mvp_beta_fieldsb_wl mvp_tbl_fieldsb tau_cfields_freeb length].
  - intros _ _ _ _ _. rw Nat.add_0_r hpl. exact.
  - move=> /andP [/andP [hbf _] hbT] /andP [htf htT] /andP [/andP [/andP [/andP [hw hno] hsp] hcnt] hT] /andP [hfr hfT].
    cbn [mvp_inst_sorts map mvp_copy_sorts mvp_set_sort mvp_fields nested_constructor_fields tau_ifields_certb tau_nopi_fieldsb decl_type nested_constructor_result].
    change (map _ T) with (mvp_inst_sorts k.1.2 T).
    move=> /andP [hnp hnT] hidx.
    rw tau_copy_ifield_certb //.
    { intros t' eb. exact (mvp_beta_okb_aok_mono _ _ _ _ (fun A hA => mvp_beta_aok_wfu (Some fd) A hA) _
        (proj1 (mvp_beta_fieldb_w_some ue Σ target md alt (Some fd) m (mvp_cap_doms caps) k q d t' hbf eb))). }
    apply (IH (mvp_beta_fdom target k q d :: fd) _ _ hbT htT); [exact hT|exact hfT|exact hnT|]. move: hidx. have -> : q + S #|T| = S q + #|T| by lia. exact.
Qed.

Context (htbl : mvp_tbl_fok Σ target md kn).
Context (hin : In k (mvp_keys Σ kn target md)) (hc : mvp_container Σ k = Some cmd)
  (hok : mvp_icontainer_ok target k cmd) (hfree : tau_container_freeb target cmd)
  {yx : bool} (hbk : mvp_beta_key_okb_wyl ue Σ target md yx alt (Some []) m (mvp_cap_doms caps) k cmd)
  (nopi : tau_nopib target mt xpredT).

Lemma tau_compile_ictor_certb b bc c : nth_error cmd.(ind_bodies) b = Some bc -> In c bc.(ind_ctors) ->
  tau_ictor_certb target mt Cn cmd xpredT k.1.2 copies m k.2 capTs (mvp_beta_xokw ue Σ) (mvp_nokdb Σ target md) c
    (nested_declaration_constructor target u #|mvp_originals Σ kn target md| (mvp_params md) (o + (base + b))
       (mvp_key_sort Σ kn target md k cmd (subst_instance k.1.2 bc.(ind_sort))) (mvp_copy_constructor Σ kn target md Cn cmd k c)) = true.
Proof.
  intros hb hcc.
  have hbt := mvp_compile_body (ft:=ft) (hxf:=hxf) Σ kn target md k cmd b bc hin hc hb.
  have hbf := proj1 (mvp_ctors_allb_spec cmd _) (proj1 (andb_prop _ _ hbk)) bc c (nth_error_In _ _ hb) hcc.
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
  apply (tau_copy_ifields_certb _ [] 0 _ (fun q => mvp_params_at (mvp_npars md) (m + q) ++ mvp_cap_args m q ++ mvp_copy_cindices k c q) (cstr_indices c) false hbf htf hf hff hnp).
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

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets.
From MetaRocq.SetModel Require Import ModelNestedNewInd.
From MetaRocq.SetModel Require Import NestedMvpNormPass.

(** ** The relation between the two blocks (syntactic part) *)

(** A field that is not a recursive argument of the block [kn], as the
    model recognises them. *)
Definition nb_nonrec (kn : kername) (ty : term) : Prop :=
  forall Δd ind' u' args' s', FixShape.decompose_prods ty sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) <> kn.

Definition nb_arg (kn : kername) (d d' : context_decl) : Prop :=
  d.(decl_body) = d'.(decl_body) /\ (d' = d \/ nb_nonrec kn d.(decl_type)).

Record nb_ctor (kn : kername) (c c' : constructor_body) : Prop := {
  nbc_indices : c'.(cstr_indices) = c.(cstr_indices);
  nbc_args : Forall2 (nb_arg kn) c.(cstr_args) c'.(cstr_args) }.

Record nb_body (kn : kername) (b b' : one_inductive_body) : Prop := {
  nbb_sort : b'.(ind_sort) = b.(ind_sort);
  nbb_indices : b'.(ind_indices) = b.(ind_indices);
  nbb_kelim : b'.(ind_kelim) = b.(ind_kelim);
  nbb_rel : b'.(ind_relevance) = b.(ind_relevance);
  nbb_projs : b.(ind_projs) = [];
  nbb_ctors : Forall2 (nb_ctor kn) b.(ind_ctors) b'.(ind_ctors) }.

Record nb_block (kn : kername) (md md' : mutual_inductive_body) : Prop := {
  nbk_params : md'.(ind_params) = md.(ind_params);
  nbk_npars : md'.(ind_npars) = md.(ind_npars);
  nbk_univs : md'.(ind_universes) = md.(ind_universes);
  nbk_bodies : Forall2 (nb_body kn) md.(ind_bodies) md'.(ind_bodies) }.

Lemma bodies_assumptions (T T' : list context_decl) :
  map decl_body T = map decl_body T' -> context_assumptions T = context_assumptions T'.
Proof.
  induction T as [|d T IH] in T' |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. rw e1. destruct (decl_body d'); [exact (IH _ e2)|f_equal; exact (IH _ e2)].
Qed.

Lemma nb_args_bodies kn Δ Δ' : Forall2 (nb_arg kn) Δ Δ' -> map decl_body Δ = map decl_body Δ'.
Proof. intros h. induction h as [|d d' Δ Δ' hd _ IH]; cbn; [reflexivity|]. f_equal; [exact (proj1 hd)|exact IH]. Qed.

Lemma nb_ctor_facts kn c c' : nb_ctor kn c c' ->
  [/\ map decl_body (List.rev c.(cstr_args)) = map decl_body (List.rev c'.(cstr_args)),
      context_assumptions c'.(cstr_args) = context_assumptions c.(cstr_args),
      #|c'.(cstr_args)| = #|c.(cstr_args)| & c'.(cstr_indices) = c.(cstr_indices)].
Proof.
  intros [hi ha]. have e := nb_args_bodies _ _ _ ha. split.
  - rw !map_rev. now f_equal.
  - symmetry. exact (bodies_assumptions _ _ e).
  - have el := f_equal (@List.length _) e. rw !length_map in el. now symmetry.
  - exact hi.
Qed.

Lemma Forall2_nth_l {A B} (R : A -> B -> Prop) l l' n a : Forall2 R l l' -> nth_error l n = Some a ->
  exists b, nth_error l' n = Some b /\ R a b.
Proof.
  intros h. induction h as [|x y l l' hxy _ IH] in n |- *; destruct n; cbn; try discriminate.
  - intros [= <-]. now exists y.
  - apply IH.
Qed.

Lemma Forall2_nth_r {A B} (R : A -> B -> Prop) l l' n b : Forall2 R l l' -> nth_error l' n = Some b ->
  exists a, nth_error l n = Some a /\ R a b.
Proof.
  intros h. induction h as [|x y l l' hxy _ IH] in n |- *; destruct n; cbn; try discriminate.
  - intros [= <-]. now exists x.
  - apply IH.
Qed.

(** ** The normalization pass produces related blocks

    [mvp_norm_block] ([NestedMvpNormPass.v]) changes only the types of
    assumption fields, and a changed field has a head that is not the
    block ([mvp_nonrecb]). *)
Lemma mvp_nonrecb_nb kn ty : mvp_nonrecb kn ty -> nb_nonrec kn ty.
Proof.
  unfold mvp_nonrecb, nb_nonrec. intros h Δd ind' u' args' s' e. rw e in h. cbn in h.
  intros <-. now rw eqb_refl in h.
Qed.

Lemma mvp_norm_nb_block lk ncs kn md md' : mvp_norm_block lk ncs kn md = Some md' -> nb_block kn md md'.
Proof.
  intros hn. destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [[_ e2 _ e4] [e5 _ e7 _ _]].
  split; [exact e4|exact e2|exact e5|].
  eapply Forall2_impl; [exact (mvp_omapi_Forall2 _ _ _ _ e7)|].
  intros b b' [i hb]. destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hb) as [cs' [hcs [hp ->]]].
  split; cbn; try reflexivity; [exact hp|].
  eapply Forall2_impl; [exact (mvp_omap_Forall2 _ _ _ hcs)|].
  intros c c'. unfold mvp_norm_ctor.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros [= <-].
  split; cbn; [reflexivity|].
  eapply Forall2_impl; [exact (mvp_omap_Forall2 _ _ _ ha)|].
  intros d d' hd. destruct (mvp_norm_decl_inv _ _ _ _ _ hd) as [t' [_ [ed [ed' hnr]]]].
  split.
  - rw ed ed'. reflexivity.
  - destruct hnr as [->|hnr]; [left; rw ed'; exact (eq_sym ed)|right; exact (mvp_nonrecb_nb _ _ hnr)].
Qed.

(** The fields of a block the pass accepts are assumptions. *)
Lemma mvp_norm_args_assumptions lk ncs kn md md' : mvp_norm_block lk ncs kn md = Some md' ->
  forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  Forall (fun d => d.(decl_body) = None) c.(cstr_args).
Proof.
  intros hn i b k c hb hc. destruct (mvp_norm_block_inv _ _ _ _ _ hn) as [_ [_ _ e7 _ _]].
  destruct (proj2 (mvp_omapi_nth _ _ _ _ e7) _ _ hb) as [b' [_ hbb]].
  destruct (mvp_norm_body_inv _ _ _ _ _ _ _ hbb) as [cs' [hcs _]].
  destruct (All2_nth_error_Some _ _ (mvp_omap_All2 _ _ _ hcs) hc) as [c' [_ hcc]].
  move: hcc. unfold mvp_norm_ctor.
  destruct (mvp_omap _ (cstr_args c)) as [args'|] eqn:ha; [|discriminate]. intros _.
  have h2 := mvp_omap_Forall2 _ _ _ ha. clear -h2.
  induction h2 as [|d d' l l' hd _ IH]; constructor; [|exact IH].
  destruct (mvp_norm_decl_inv _ _ _ _ _ hd) as [t' [_ [ed _]]]. now rw ed.
Qed.

Module ModelNestedNormBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCert Z C.
Import L.
Set Default Goal Selector "!".

(** ** Telescopes with equal denotations *)

Section Tele.
Context (g : genv) (v : valuation).

(** The types of [T] and [T'] denote the same sets, at the environments
    the values of [T] reach. *)
Fixpoint teqv (T T' : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T, T' with
  | d :: T, d' :: T' =>
    match d.(decl_body) with
    | Some b => teqv T T' (scons (interp g v γ b) γ)
    | None => interp g v γ d.(decl_type) ≡ interp g v γ d'.(decl_type) ∧
              (∀ a ∈ interp g v γ d.(decl_type), teqv T T' (scons a γ))
    end
  | _, _ => TrueS
  end.

Lemma tenv_bodies T T' γ bs : map decl_body T = map decl_body T' -> tenv g v T γ bs = tenv g v T' γ bs.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [reflexivity|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d); apply IH; exact e2.
Qed.

Lemma teqv_tsat_fwd T T' γ bs : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tsat g v T γ bs -> tsat g v T' γ bs.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [intros _ _ h; exact h|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d) as [b|].
  - intros he. exact (IH _ _ _ e2 he).
  - intros [et he] [h1 h2]. split.
    + exact (transpS (fun X => hd ∅ bs ∈ X) et h1).
    + exact (IH _ _ _ e2 (he _ h1) h2).
Qed.

Lemma teqv_tsat_bwd T T' γ bs : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tsat g v T' γ bs -> tsat g v T γ bs.
Proof.
  induction T as [|d T IH] in T', γ, bs |- *; destruct T' as [|d' T']; cbn; try discriminate; [intros _ _ h; exact h|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d) as [b|].
  - intros he. exact (IH _ _ _ e2 he).
  - intros [et he] [h1 h2].
    pose proof (h1' := transpS (fun X => hd ∅ bs ∈ X) (sym et) h1). split; [exact h1'|].
    exact (IH _ _ _ e2 (he _ h1') h2).
Qed.

Lemma teqv_tsmall n T T' γ : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tsmall g v n T' γ -> tsmall g v n T γ.
Proof.
  induction T as [|d T IH] in T', γ |- *; destruct T' as [|d' T']; cbn; try discriminate; [intros _ _ h; exact h|].
  intros [= e1 e2]. rw -e1. destruct (decl_body d) as [b|].
  - intros he. exact (IH _ _ e2 he).
  - intros [et he] [h1 h2]. split.
    + exact (transpS (fun X => X ∈ 𝕍 n) (sym et) h1).
    + intros a ha. apply (IH _ _ e2 (he a ha)). apply h2. exact (transpS (fun X => a ∈ X) et ha).
Qed.

Lemma teqv_tset T T' γ : map decl_body T = map decl_body T' -> teqv T T' γ ->
  tset g v T γ ≡ tset g v T' γ.
Proof.
  intros e he. have ea := bodies_assumptions _ _ e.
  apply ZFext; intros x hx; apply in_tset in hx; apply in_tset;
    destruct hx as [bs [h1 [h2 h3]]]; exists bs; split; try exact h1; split.
  - rw -ea. exact h2.
  - exact (teqv_tsat_fwd _ _ _ _ e he h3).
  - rw ea. exact h2.
  - exact (teqv_tsat_bwd _ _ _ _ e he h3).
Qed.

End Tele.

(** ** Telescopes whose types are equal in the model, field by field

    The form a typed conversion gives: the [q]-th types are equal at every
    environment that satisfies the context the [q]-th type of [T] is typed
    in. *)
Section Tele2.
Context (g : genv) (w : valuation).

Fixpoint tele_ceqv (Γ : context) (T T' : list context_decl) : SProp :=
  match T, T' with
  | d :: T, d' :: T' =>
    (forall γ, sat_ctx g w γ Γ -> interp g w γ d.(decl_type) ≡ interp g w γ d'.(decl_type)) ∧
    tele_ceqv (d :: Γ) T T'
  | _, _ => TrueS
  end.

Lemma tele_ceqv_teqv T T' Γ γ : Forall (fun d => d.(decl_body) = None) T ->
  sat_ctx g w γ Γ -> tele_ceqv Γ T T' -> teqv g w T T' γ.
Proof.
  intros ha. induction ha as [|d T hd _ IH] in T', Γ, γ |- *; destruct T' as [|d' T']; cbn;
    try (intros; exact ttS).
  rw hd. intros hγ [h1 h2]. split; [exact (h1 γ hγ)|].
  intros a ha'. apply (IH T' (d :: Γ)); [|exact h2].
  split; [exact hγ|split; [exact ha'|rw hd; exact ttS]].
Qed.

Lemma sat_ass_ctx Δ E : Forall (fun d => d.(decl_body) = None) Δ -> sat_ass g w E Δ -> sat_ctx g w E Δ.
Proof.
  intros ha. induction ha as [|d Δ hd _ IH] in E |- *; cbn; [intros; exact ttS|].
  rw hd. intros [h1 h2]. split; [exact (IH _ h1)|split; [exact h2|exact ttS]].
Qed.

End Tele2.

Lemma mapi_rec_eqS_two {A} (f f' : nat -> A -> ZFSet) l l' n : #|l| = #|l'| ->
  (forall k a a', nth_error l k = Some a -> nth_error l' k = Some a' -> f (n + k) a ≡ f' (n + k) a') ->
  mapi_rec f l n ≡ mapi_rec f' l' n.
Proof.
  induction l as [|a l IH] in l', n |- *; destruct l' as [|a' l']; cbn; try discriminate; [reflexivity|].
  intros [= el] h. refine (fequal2 (fun x y => x :: y) _ _).
  - specialize (h 0 a a' eq_refl eq_refl). now rw Nat.add_0_r in h.
  - apply IH; [exact el|]. intros k b b' hk hk'. specialize (h (S k) b b' hk hk'). now rw Nat.add_succ_r in h.
Qed.

(** ** The transport *)

Section Transport.
Context {cf : checker_flags}.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (kn : kername).
Context (md md' : mutual_inductive_body) (g0 g : genv).

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σc := (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro).
Abbreviation Σn := (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro).

Context (wfr : wf Σr) (fkn : fresh_global kn rest).
Context (modeled0 : realized_env_model Σr g0) (modeled : realized_env_model Σn g).
Context (agree : genv_agree (fun c => negb (kn == c)) g g0).
Context (hud : on_udecl univs md.(ind_universes)) (mono : md.(ind_universes) = Monomorphic_ctx).
Context (rel : nb_block kn md md').
Context (hnov : md.(ind_variance) = None).
Context (cls : closedu_mindb md) (cls' : closedu_mindb md').
Context (clo : forall i b, nth_error md.(ind_bodies) i = Some b -> ind_closed (declared_name Σc) md b).
(** The semantic hypothesis: the constructor telescopes of the two blocks
    denote the same sets, at parameters that fit. *)
Context (heq : forall w pv i b b' k c c',
  satisfies w (global_ext_constraints (Σn, md.(ind_universes))) ->
  tsat g w (ptel md) junk pv ->
  nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' ->
  nth_error b.(ind_ctors) k = Some c -> nth_error b'.(ind_ctors) k = Some c' ->
  teqv g w (ctel c) (ctel c') (penv g w md pv)).

Let hg : genv_ok g := rm_ok _ _ modeled.

Lemma nb_decl ind mdecl idecl : declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  mdecl = md /\ nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl.
Proof.
  intros [hdm hn] hm. rw hm in hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]].
  - injection e as <-. split; [reflexivity|exact hn].
  - now elim hne.
Qed.

Lemma nb_decl' i b' : nth_error md'.(ind_bodies) i = Some b' ->
  declared_inductive Σn (mkInd kn i) md' b'.
Proof. intros hb. split; [|exact hb]. left. reflexivity. Qed.

Lemma nb_body_at i b : nth_error md.(ind_bodies) i = Some b ->
  exists b', nth_error md'.(ind_bodies) i = Some b' /\ nb_body kn b b'.
Proof. exact (Forall2_nth_l _ _ _ _ _ (nbk_bodies _ _ _ rel)). Qed.

Lemma nb_projs_nil i b : nth_error md.(ind_bodies) i = Some b -> b.(ind_projs) = [].
Proof. intros hb. destruct (nb_body_at _ _ hb) as [b' [_ rb]]. exact (nbb_projs _ _ _ rb). Qed.

Lemma nb_ctor_at b b' k c : nb_body kn b b' -> nth_error b.(ind_ctors) k = Some c ->
  exists c', nth_error b'.(ind_ctors) k = Some c' /\ nb_ctor kn c c'.
Proof. intros hb. exact (Forall2_nth_l _ _ _ _ _ (nbb_ctors _ _ _ hb)). Qed.

Lemma nb_ctor_at' b b' k c' : nb_body kn b b' -> nth_error b'.(ind_ctors) k = Some c' ->
  exists c, nth_error b.(ind_ctors) k = Some c /\ nb_ctor kn c c'.
Proof. intros hb. exact (Forall2_nth_r _ _ _ _ _ (nbb_ctors _ _ _ hb)). Qed.

Lemma nb_ptel : ptel md' = ptel md.
Proof. rw /ptel (nbk_params _ _ _ rel). reflexivity. Qed.

Lemma nb_penv w pv : penv g w md' pv = penv g w md pv.
Proof. rw /penv nb_ptel. reflexivity. Qed.

Lemma nb_pars_fit w args : pars_fit g md w args -> pars_fit g md' w args.
Proof. rw /pars_fit nb_ptel (nbk_npars _ _ _ rel). exact (fun h => h). Qed.

Lemma nb_pars_fit' w args : pars_fit g md' w args -> pars_fit g md w args.
Proof. rw /pars_fit nb_ptel (nbk_npars _ _ _ rel). exact (fun h => h). Qed.

Lemma nb_informative b b' : nb_body kn b b' -> ind_informative b' <-> ind_informative b.
Proof.
  intros hb. unfold ind_informative. rw (nbb_kelim _ _ _ hb).
  have h := nbb_ctors _ _ _ hb. split; (intros [hc|hk]; [left|right; exact hk]); intros e; apply hc.
  - rw e in h. now inversion h.
  - rw e in h. now inversion h.
Qed.

Lemma nb_sat_nil φ v : satisfies v (global_ext_constraints (Σc, φ)) ->
  satisfies (subst_instance_valuation [] v) (global_ext_constraints (Σn, md.(ind_universes))).
Proof.
  intros hv. refine (instance_valuation_satisfies Σc Σr φ md.(ind_universes) [] v wfr eq_refl hud _ hv).
  rw mono. reflexivity.
Qed.

Lemma nb_nil φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u -> u = [].
Proof. rw mono. cbn. destruct u; [reflexivity|discriminate]. Qed.

Lemma nb_ptel_closed : closedu_ctxb (ptel md).
Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params md cls). Qed.

(** *** The carrier and the fitting of constructors *)

Section At.
Context (w : valuation) (pv : list ZFSet) (i : nat) (b b' : one_inductive_body).
Context (hw : satisfies w (global_ext_constraints (Σn, md.(ind_universes)))).
Context (hpv : tsat g w (ptel md) junk pv).
Context (hb : nth_error md.(ind_bodies) i = Some b) (hb' : nth_error md'.(ind_bodies) i = Some b').
Context (rb : nb_body kn b b').

Lemma nb_cindices c c' bs : nb_ctor kn c c' ->
  cindices g w md' c' pv bs = cindices g w md c pv bs.
Proof.
  intros rc. destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ e4].
  rw /cindices e4 nb_penv /ctel (tenv_bodies g w _ _ _ bs e1). reflexivity.
Qed.

Lemma nb_fits_fwd iv k bs : ctor_fits g w md b pv iv k bs -> ctor_fits g w md' b' pv iv k bs.
Proof.
  unfold ctor_fits. destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc; [|intros []].
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]]. rw hc'.
  destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 _ _].
  intros [h1 [h2 h3]]. split; [rw e2; exact h1|split].
  - rw nb_penv. exact (teqv_tsat_fwd g w _ _ _ _ e1 (heq w pv i b b' k c c' hw hpv hb hb' hc hc') h2).
  - rw (nb_cindices c c' bs rc). exact h3.
Qed.

Lemma nb_fits_bwd iv k bs : ctor_fits g w md' b' pv iv k bs -> ctor_fits g w md b pv iv k bs.
Proof.
  unfold ctor_fits. destruct (nth_error (ind_ctors b') k) as [c'|] eqn:hc'; [|intros []].
  destruct (nb_ctor_at' _ _ _ _ rb hc') as [c [hc rc]]. rw hc.
  destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 _ _].
  intros [h1 [h2 h3]]. split; [rw -e2; exact h1|split].
  - rw nb_penv in h2. exact (teqv_tsat_bwd g w _ _ _ _ e1 (heq w pv i b b' k c c' hw hpv hb hb' hc hc') h2).
  - rw -(nb_cindices c c' bs rc). exact h3.
Qed.

Lemma nb_carrier : ind_carrier g w md b pv ≡ ind_carrier g w md' b' pv.
Proof.
  unfold ind_carrier. rw (nbb_sort _ _ _ rb).
  destruct (Sort.is_propositional (ind_sort b)); [reflexivity|].
  apply fequal. unfold mapi. apply mapi_rec_eqS_two.
  - exact (Forall2_length (nbb_ctors _ _ _ rb)).
  - intros k c c' hc hc'. cbn.
    destruct (nb_ctor_at _ _ _ _ rb hc) as [c2 [hc2 rc]]. rw hc' in hc2. injection hc2 as <-.
    destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
    refine (fequal (fun X => repl X _) _). rw nb_penv.
    exact (teqv_tset g w _ _ _ e1 (heq w pv i b b' k c c' hw hpv hb hb' hc hc')).
Qed.

Lemma nb_ctor_val k bs : ctor_val b' k bs = ctor_val b k bs.
Proof. rw /ctor_val (nbb_sort _ _ _ rb). reflexivity. Qed.

End At.

Lemma nb_ind_sem u v args i b b' :
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σn, md.(ind_universes))) ->
  pars_fit g md (subst_instance_valuation u v) args ->
  nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' -> nb_body kn b b' ->
  ind_sem g md b u v args ≡ ind_sem g md' b' u v args.
Proof.
  intros hw hf hb hb' rb. unfold ind_sem. cbn zeta. rw (nbk_npars _ _ _ rel).
  pose proof (hpv := sndS hf).
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 [k [bs [h2 h3]]]]; split.
  - exact (transpS (fun X => x ∈ X) (nb_carrier _ _ i b b' hw hpv hb hb' rb) h1).
  - exists k, bs. split; [rw (nb_ctor_val b b' rb); exact h2|].
    exact (nb_fits_fwd _ _ i b b' hw hpv hb hb' rb _ _ _ h3).
  - exact (transpS (fun X => x ∈ X) (sym (nb_carrier _ _ i b b' hw hpv hb hb' rb)) h1).
  - exists k, bs. split; [rw -(nb_ctor_val b b' rb); exact h2|].
    exact (nb_fits_bwd _ _ i b b' hw hpv hb hb' rb _ _ _ h3).
Qed.

(** *** The eighteen fields *)

Ltac nb_open hd hm i b b' hb hb' rb :=
  destruct (nb_decl _ _ _ hd hm) as [-> hb]; cbn in hm, hb; subst;
  destruct (nb_body_at _ _ hb) as [b' [hb' rb]].

Lemma nb_ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_informative idecl ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  pars_fit g mdecl (subst_instance_valuation u v) args ->
  Box (g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args).
Proof.
  intros φ [m i] mdecl b u v args hd hm hinf hu hv hf.
  nb_open hd hm i b b' hb hb' rb.
  have eu := nb_nil _ _ hu. subst u.
  have hu' : consistent_instance_ext (Σn, φ) md'.(ind_universes) [].
  { rw (nbk_univs _ _ _ rel). exact hu. }
  pose proof (hf' := nb_pars_fit _ _ hf).
  destruct (rm_ind _ _ modeled φ (mkInd kn i) md' b' [] v args (nb_decl' i b' hb')
              (proj2 (nb_informative _ _ rb) hinf) hu' hv hf') as [h].
  constructor. exact (trans h (sym (nb_ind_sem [] v args i b b' (nb_sat_nil φ v hv) hf hb hb' rb))).
Qed.

Lemma nb_ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  x ∈ g.(g_ind) ind u v args ->
  Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
       x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x).
Proof.
  intros φ [m i] mdecl b u v args x hd hm hinf hv hx.
  nb_open hd hm i b b' hb hb' rb.
  destruct (rm_sub _ _ modeled φ (mkInd kn i) md' b' u v args x (nb_decl' i b' hb')
              (proj2 (nb_informative _ _ rb) hinf) hv hx) as [h].
  constructor. destruct h as [hf'' [hx' _]]. pose proof (hf' := nb_pars_fit' _ _ hf'').
  split; [exact hf'|split].
  - pose proof (hf0 := pars_fit_inst g md v u [] args hg nb_ptel_closed hf').
    have hbc := closedu_mindb_body md i b cls hb.
    have hbc' := closedu_mindb_body md' i b' cls' hb'.
    pose proof (h1 := transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 g v u [] md' b' hg (closedu_mindb_params md' cls') hbc')) hx').
    pose proof (h2 := transpS (fun X => x ∈ X)
             (sym (nb_ind_sem [] v args i b b' (nb_sat_nil φ v hv) hf0 hb hb' rb)) h1).
    exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 g v [] u md b hg (closedu_mindb_params md cls) hbc)) h2).
  - apply projs_ok_nil. exact (nbb_projs _ _ _ rb).
Qed.

Lemma nb_ni_empty : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
  pars_fit g mdecl (subst_instance_valuation u v) args ->
  Box (g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros [m i] mdecl b u v args hd hm hinf hf.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (hf' := nb_pars_fit _ _ hf).
  have hinf' : ~ ind_informative b' by intros h; apply hinf; exact (proj1 (nb_informative _ _ rb) h).
  pose proof (h := rm_empty _ _ modeled (mkInd kn i) md' b' u v args (nb_decl' i b' hb') hinf' hf').
  rw (nbb_sort _ _ _ rb) in h. exact h.
Qed.

Lemma nb_ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_ctors) = [] -> x ∈ g.(g_ind) ind u v args -> Box FalseS.
Proof.
  intros [m i] mdecl b u v args x hd hm hc hx.
  nb_open hd hm i b b' hb hb' rb.
  have hc' : b'.(ind_ctors) = [].
  { have h := nbb_ctors _ _ _ rb. rw hc in h. now inversion h. }
  exact (rm_noctors _ _ modeled (mkInd kn i) md' b' u v args x (nb_decl' i b' hb') hc' hx).
Qed.

Lemma nb_ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
Proof.
  intros [m i] k mdecl b u v args hd hm.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (h := rm_ctor _ _ modeled (mkInd kn i) k md' b' u v args (nb_decl' i b' hb')).
  rw /ctor_sem (nb_ctor_val b b' rb) (nbk_npars _ _ _ rel) in h. exact h.
Qed.

Lemma nb_branch_sem b b' k u v pv cv : nb_body kn b b' ->
  branch_sem g md' b' k u v pv cv = branch_sem g md b k u v pv cv.
Proof.
  intros rb. unfold branch_sem.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hc.
  - destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]]. rw hc'. cbn zeta.
    destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 e3 _].
    rw e2 e3 nb_penv /branch_bs (nbb_sort _ _ _ rb). apply map_ext. intros n.
    rw /ctel (tenv_bodies g _ _ _ _ _ e1). reflexivity.
  - destruct (nth_error (ind_ctors b') k) as [c'|] eqn:hc'; [|reflexivity].
    destruct (nb_ctor_at' _ _ _ _ rb hc') as [c [hc2 _]]. rw hc in hc2. discriminate.
Qed.

Lemma nb_ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
Proof.
  intros [m i] k mdecl b u v pv cv hd hm.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (h := rm_branch _ _ modeled (mkInd kn i) k md' b' u v pv cv (nb_decl' i b' hb')).
  rw (nb_branch_sem b b' k u v pv cv rb) in h. exact h.
Qed.

Lemma nb_ni_closed : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
Proof.
  intros [m i] mdecl b hd hm. destruct (nb_decl _ _ _ hd hm) as [-> hb]. exact (clo _ _ hb).
Qed.

Lemma nb_ni_udecl : forall mdecl, declared_minductive Σc kn mdecl ->
  on_udecl Σc.(universes) mdecl.(ind_universes).
Proof.
  intros mdecl hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. exact hud.
Qed.

Lemma nb_ni_small : forall ind mdecl idecl k cdecl v pv,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat g v (ptel mdecl) junk pv ->
  Box (tsmall g v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv g v mdecl pv)).
Proof.
  intros [m i] mdecl b k c v pv hd hm hc hv hprop hl hpv.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
  have hv' : satisfies v (global_ext_constraints (Σn, md'.(ind_universes))) by rw (nbk_univs _ _ _ rel).
  have hprop' : Sort.is_propositional b'.(ind_sort) = false by rw (nbb_sort _ _ _ rb).
  have hl' : #|pv| = context_assumptions md'.(ind_params) by rw (nbk_params _ _ _ rel).
  assert (hpv' : tsat g v (ptel md') junk pv) by (rw nb_ptel; exact hpv).
  destruct (rm_small _ _ modeled (mkInd kn i) md' b' k c' v pv (nb_decl' i b' hb') hc' hv' hprop' hl' hpv') as [h].
  constructor. rw (nbb_sort _ _ _ rb) nb_penv in h.
  exact (teqv_tsmall g v _ _ _ _ e1 (heq v pv i b b' k c c' hv hpv hb hb' hc hc') h).
Qed.

Lemma nb_ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
Proof.
  intros [m i] mdecl b s k c hd hm hp hs hk hc.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  refine (rm_single_ctors _ _ modeled (mkInd kn i) md' b' s k c' (nb_decl' i b' hb') _ hs _ hc').
  - rw (nbb_sort _ _ _ rb). exact hp.
  - rw (nbb_kelim _ _ _ rb). exact hk.
Qed.

Lemma nb_ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat g v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
  Box (all_in (fun x => x ≡ ∅) bs).
Proof.
  intros [m i] mdecl b s c v pv bs hd hm hp hs hk hc hv hl hpv hbs hsat.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 e2 _ _].
  refine (rm_single_args _ _ modeled (mkInd kn i) md' b' s c' v pv bs (nb_decl' i b' hb') _ hs _ hc' _ _ _ _ _).
  - rw (nbb_sort _ _ _ rb). exact hp.
  - rw (nbb_kelim _ _ _ rb). exact hk.
  - rw (nbk_univs _ _ _ rel). exact hv.
  - rw (nbk_params _ _ _ rel). exact hl.
  - rw nb_ptel. exact hpv.
  - rw e2. exact hbs.
  - rw nb_penv. exact (teqv_tsat_fwd g v _ _ _ _ e1 (heq v pv i b b' 0 c c' hv hpv hb hb' hc hc') hsat).
Qed.

Lemma nb_ni_irr : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
Proof.
  intros [m i] mdecl b hd hm hr.
  nb_open hd hm i b b' hb hb' rb.
  rw -(nbb_sort _ _ _ rb). apply (rm_irr _ _ modeled (mkInd kn i) md' b' (nb_decl' i b' hb')).
  rw (nbb_rel _ _ _ rb). exact hr.
Qed.

Lemma nb_ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
  declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| -> rec_step g kn mdecl u v P ->
  forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> Box (P j a x).
Proof.
  intros φ mdecl u v P hdm hv hu hstep j a x hx.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. rw mono in hu. destruct u; [|discriminate]. clear hu.
  have hu' : #|@nil Universe.t| = #|abstract_instance md'.(ind_universes)|.
  { rw (nbk_univs _ _ _ rel) mono. reflexivity. }
  refine (rm_rec _ _ modeled φ kn md' [] v P _ hv hu' _ j a x hx); [left; reflexivity|].
  intros i b' k c' pv iv bs hb' hc' hl hpv hfit hih.
  destruct (Forall2_nth_r _ _ _ _ _ (nbk_bodies _ _ _ rel) hb') as [b [hb rb]].
  destruct (nb_ctor_at' _ _ _ _ rb hc') as [c [hc rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
  rw nb_ptel in hpv. rw (nbk_npars _ _ _ rel) in hl.
  have hw := nb_sat_nil φ v hv.
  rw (nb_ctor_val b b' rb). apply (hstep i b k c pv iv bs hb hc hl hpv).
  - exact (nb_fits_bwd _ _ i b b' hw hpv hb hb' rb _ _ _ hfit).
  - intros q dd Δd ind' u' args' s' hq hbd hdec hind.
    destruct (Forall2_nth_l _ _ _ _ _ (nbc_args _ _ _ rc) hq) as [dd' [hq' [_ [->|hnr]]]].
    + pose proof (h := hih q dd Δd ind' u' args' s' hq' hbd hdec hind).
      rw nb_penv /ctel -(tenv_bodies g _ _ _ _ bs e1) in h. exact h.
    + elim (hnr _ _ _ _ _ hdec hind).
Qed.

Lemma nb_ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
Proof.
  intros [m i] mdecl b k c q dd Δd ind' u' args' s' hd hm hc hq hbd hdec hind.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (Forall2_nth_l _ _ _ _ _ (nbc_args _ _ _ rc) hq) as [dd' [hq' [_ [->|hnr]]]].
  - pose proof (h := rm_recarg _ _ modeled (mkInd kn i) md' b' k c' q dd Δd ind' u' args' s'
      (nb_decl' i b' hb') hc' hq' hbd hdec hind).
    rw /abstract_ind_instance (nbk_univs _ _ _ rel) in h. exact h.
  - elim (hnr _ _ _ _ _ hdec hind).
Qed.

Lemma nb_ni_idxcl : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros [m i] mdecl b hd hm.
  nb_open hd hm i b b' hb hb' rb.
  pose proof (h := rm_idxcl _ _ modeled (mkInd kn i) md' b' (nb_decl' i b' hb')).
  rw (nbk_params _ _ _ rel) (nbb_indices _ _ _ rb) in h. exact h.
Qed.

Lemma nb_ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat g v (ptel mdecl) junk pv ->
  tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
  Box (tsat g v (List.rev idecl.(ind_indices)) (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs)).
Proof.
  intros [m i] mdecl b k c v pv bs hd hm hc hv hl hpv hsat.
  nb_open hd hm i b b' hb hb' rb.
  destruct (nb_ctor_at _ _ _ _ rb hc) as [c' [hc' rc]].
  destruct (nb_ctor_facts _ _ _ rc) as [e1 _ _ _].
  have hv' : satisfies v (global_ext_constraints (Σn, md'.(ind_universes))) by rw (nbk_univs _ _ _ rel).
  have hl' : #|pv| = context_assumptions md'.(ind_params) by rw (nbk_params _ _ _ rel).
  assert (hpv' : tsat g v (ptel md') junk pv) by (rw nb_ptel; exact hpv).
  assert (hsat' : tsat g v (ctel c') (penv g v md' pv) bs).
  { rw nb_penv. exact (teqv_tsat_fwd g v _ _ _ _ e1 (heq v pv i b b' k c c' hv hpv hb hb' hc hc') hsat). }
  pose proof (h := rm_cidx _ _ modeled (mkInd kn i) md' b' k c' v pv bs (nb_decl' i b' hb') hc' hv' hl' hpv' hsat').
  rw (nbb_indices _ _ _ rb) nb_penv (nb_cindices v pv c c' bs rc) in h. exact h.
Qed.

Definition nb_new_ind_model : new_ind_model Σc g kn.
Proof.
  refine {| ni_ind := nb_ni_ind; ni_sub := nb_ni_sub; ni_empty := nb_ni_empty; ni_noctors := nb_ni_noctors;
            ni_ctor := nb_ni_ctor; ni_branch := nb_ni_branch; ni_closed := nb_ni_closed;
            ni_udecl := nb_ni_udecl; ni_small := nb_ni_small; ni_single_ctors := nb_ni_single_ctors;
            ni_single_args := nb_ni_single_args; ni_irr := nb_ni_irr; ni_rec := nb_ni_rec;
            ni_recarg := nb_ni_recarg; ni_idxcl := nb_ni_idxcl; ni_cidx := nb_ni_cidx |}.
  - intros [m i] mdecl b hd hm hp. destruct (nb_decl _ _ _ hd hm) as [-> hb]. elim hp. exact (nb_projs_nil _ _ hb).
  - intros [m i] mdecl b c v pv bs hd hm hp. destruct (nb_decl _ _ _ hd hm) as [-> hb]. elim hp. exact (nb_projs_nil _ _ hb).  - (* no variance on a nested block ([mvp_block_okb]) *)
    intros φ [m i] mdecl b vr u u' v args hd hm hvr. destruct (nb_decl _ _ _ hd hm) as [-> _].
    rw hnov in hvr. discriminate.
Defined.

(** The model of the normalized block is a model of the declared one. *)
Theorem nb_env_model_cons : realized_env_model Σc g.
Proof. exact (env_model_cons_ind univs retro kn md rest g0 g fkn modeled0 hg agree nb_new_ind_model). Qed.

End Transport.

(** ** Field-by-field equality from typed conversions

    The conversions the normalization pass certifies ([tconv_ctx], in the
    context of the declared fields) are equalities in a model of the
    environment they hold in. *)
Lemma tele_ceqv_snoc g w Γ T T' d d' : #|T| = #|T'| -> tele_ceqv g w Γ T T' ->
  (forall γ, sat_ctx g w γ (List.rev T ++ Γ) -> interp g w γ d.(decl_type) ≡ interp g w γ d'.(decl_type)) ->
  tele_ceqv g w Γ (T ++ [d]) (T' ++ [d']).
Proof.
  induction T as [|d0 T IH] in Γ, T' |- *; destruct T' as [|d0' T']; cbn; try discriminate.
  - intros _ _ h. split; [exact h|exact ttS].
  - intros [= e] [h1 h2] h. split; [exact h1|]. apply (IH _ _ e h2).
    intros γ hγ. apply h. rw -app_assoc. exact hγ.
Qed.

Lemma tconv_ctx_length {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ Δ' :
  tconv_ctx Σ Γ Δ Δ' -> #|Δ| = #|Δ'|.
Proof. induction 1; cbn; congruence. Qed.

Lemma tconv_tele_ceqv {cf : checker_flags} (Σ : global_env) (g : genv) φ w Γ Δ Δ' :
  (forall Γ0 t u A, convSpec0 typing (Σ, φ) Γ0 t u A -> Pcm (Σ, φ) g Γ0 t u A) ->
  satisfies w (global_ext_constraints (Σ, φ)) ->
  tconv_ctx (Σ, φ) Γ Δ Δ' -> tele_ceqv g w Γ (List.rev Δ) (List.rev Δ').
Proof.
  intros snd hw. induction 1 as [|Δ Δ' na s A A' hc IH cv]; cbn; [exact ttS|].
  apply tele_ceqv_snoc; [rw !List.length_rev; exact (tconv_ctx_length _ _ _ _ hc)|exact IH|].
  intros γ hγ. rw rev_involutive in hγ. cbn.
  destruct (snd _ _ _ _ cv) as [h]. exact (sndS (h w γ hw hγ)).
Qed.

(** The transport from the field-by-field form, for blocks without let-ins. *)
Theorem nb_env_model_cons_tele {cf : checker_flags} univs retro rest kn md md' (g0 g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g0 ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro) g ->
  genv_agree (fun c => negb (kn == c)) g g0 ->
  on_udecl univs md.(ind_universes) -> md.(ind_universes) = Monomorphic_ctx ->
  nb_block kn md md' -> md.(ind_variance) = None -> closedu_mindb md -> closedu_mindb md' ->
  (forall i b, nth_error md.(ind_bodies) i = Some b ->
     ind_closed (declared_name (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)) md b) ->
  Forall (fun d => d.(decl_body) = None) md.(ind_params) ->
  (forall i b k c, nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
     Forall (fun d => d.(decl_body) = None) c.(cstr_args)) ->
  (forall w i b b' k c c',
     satisfies w (global_ext_constraints (mk_global_env univs ((kn, InductiveDecl md') :: rest) retro, md.(ind_universes))) ->
     nth_error md.(ind_bodies) i = Some b -> nth_error md'.(ind_bodies) i = Some b' ->
     nth_error b.(ind_ctors) k = Some c -> nth_error b'.(ind_ctors) k = Some c' ->
     tele_ceqv g w md.(ind_params) (ctel c) (ctel c')) ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) g.
Proof.
  intros wfr fkn m0 m agree hud mono rel hnov cls cls' clo hpa hca htele.
  refine (nb_env_model_cons univs retro rest kn md md' g0 g wfr fkn m0 m agree hud mono rel hnov cls cls' clo _).
  intros w pv i b b' k c c' hw hpv hb hb' hc hc'.
  apply (tele_ceqv_teqv g w _ _ md.(ind_params)).
  - apply Forall_rev. exact (hca i b k c hb hc).
  - apply sat_ass_ctx; [exact hpa|]. exact (tsat_sat_ass g w _ _ _ hpv).
  - exact (htele w i b b' k c c' hw hb hb' hc hc').
Qed.

End ModelNestedNormBlock.
