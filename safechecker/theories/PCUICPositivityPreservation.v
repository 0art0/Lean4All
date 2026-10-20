(* Distributed under the terms of the MIT license. *)
(** Syntactic invariants used to transport constructor positivity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICInduction PCUICLiftSubst PCUICClosed.
From MetaRocq.SafeChecker Require Import PCUICConstructorType PCUICPositivityReduce.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICDeepNormalDeterminism.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positive_cstr.

Lemma no_ind_occ_lift kn t n k :
  no_ind_occ kn (lift n k t) = no_ind_occ kn t.
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn in *; autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    solve_all; try easy.
  - unfold map_predicate_k, map_branch_k. cbn.
    autorewrite with map. rw IHt b. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
  - unfold map_def, test_def. cbn. repeat (f_equal; solve_all).
Qed.

Lemma no_block_occ_context kn Γ Γ' t (lengths : #|Γ| = #|Γ'|) :
  no_block_occ kn Γ t = no_block_occ kn Γ' t.
Proof. unfold no_block_occ. now rw lengths. Qed.

(** Weak-head evaluation of a constructor telescope only eliminates leading
    lets. Its product and inductive heads cannot take a computational step. *)
Lemma positive_constructor_head_step {cf : checker_flags} {Σ : global_env_ext}
    kn md i Γ t u (positive : positive_cstr Σ kn md i Γ t)
    (reduced : whred1 Σ Γ t u) : positive_cstr Σ kn md i Γ u.
Proof.
  destruct positive.
  - exfalso. pose proof (step_not_value_former _ _ _ reduced) as impossible.
    discriminate impossible.
  - depelim reduced; try head_absurd. exact positive.
  - exfalso. pose proof (step_not_value_former _ _ _ reduced) as impossible.
    discriminate impossible.
Qed.

Theorem positive_constructor_head_reduction {cf : checker_flags} {Σ : global_env_ext}
    kn md i Γ t u (reduced : whred Σ Γ t u) :
  positive_cstr Σ kn md i Γ t -> positive_cstr Σ kn md i Γ u.
Proof.
  unfold whred in reduced. depind reduced; intro positive.
  - exact positive.
  - apply IHreduced2. eapply positive_constructor_head_step; eassumption.
Qed.

Section BlockTransport.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (source target : mutual_inductive_body)
  (universes : source.(ind_universes) = target.(ind_universes))
  (arities : All2 (fun b b' => ind_realargs b = ind_realargs b')
    source.(ind_bodies) target.(ind_bodies)).

Lemma positive_block_lookup ind body
    (declared : mdecl_at_i kn source body ind) :
  {body' & (ind_realargs body = ind_realargs body') * mdecl_at_i kn target body' ind}.
Proof.
  destruct declared as [name lookup].
  destruct (All2_nth_error_Some _ _ arities lookup) as [body' [found counts]].
  exists body'. split; [exact counts|now split].
Qed.

(** Names and cached sorts may be rebuilt independently. This relation keeps
    the declaration's type and optional value, which positivity inspects. *)
Definition same_context_terms :=
  All2 (fun d d' : context_decl =>
    (d.(decl_body) = d'.(decl_body)) * (d.(decl_type) = d'.(decl_type))).

Lemma same_context_terms_subst Γ Γ' σ k
    (related : same_context_terms Γ Γ') :
  same_context_terms (subst_context σ k Γ) (subst_context σ k Γ').
Proof.
  induction related as [|d d' Γ Γ' [values types] tail ih]; [constructor|].
  rw !subst_context_snoc. constructor; [|exact ih].
  unfold subst_decl, map_decl. cbn.
  rw (All2_length tail) values types. split; reflexivity.
Qed.

Lemma same_context_terms_variables Γ Γ' k
    (related : same_context_terms Γ Γ') :
  to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof.
  unfold to_extended_list_k.
  generalize (@nil term). induction related as [|d d' Γ Γ' [values types] tail ih] in k |- *;
    intros acc; cbn; [reflexivity|].
  destruct d as [na b A s], d' as [na' b' A' s']. cbn in values |- *.
  rw values. destruct b'; cbn; now rw ih.
Qed.

(** Positivity substitutes local definitions, discarding their type
    annotations. Only assumption types and definition values must agree. *)
Definition same_positivity_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_body) = d'.(decl_body)) *
    match d.(decl_body) with
    | Some _ => True
    | None => d.(decl_type) = d'.(decl_type)
    end).

Lemma same_context_terms_positivity Γ Γ'
    (related : same_context_terms Γ Γ') : same_positivity_fields Γ Γ'.
Proof.
  eapply All2_impl; [exact related|].
  intros d d' [values types]. split; [exact values|].
  destruct d.(decl_body); [exact I|exact types].
Qed.

Lemma same_positivity_fields_subst Γ Γ' σ k
    (related : same_positivity_fields Γ Γ') :
  same_positivity_fields (subst_context σ k Γ) (subst_context σ k Γ').
Proof.
  induction related as [|d d' Γ Γ' [values types] tail ih]; [constructor|].
  rw !subst_context_snoc. constructor; [|exact ih].
  destruct d as [na [b|] A s], d' as [na' b' A' s'];
    cbn in values, types; rw -values; unfold subst_decl, map_decl; cbn;
    rw (All2_length tail); split; try reflexivity; try exact I; now rw types.
Qed.

Lemma same_positivity_fields_variables Γ Γ' k
    (related : same_positivity_fields Γ Γ') :
  to_extended_list_k Γ k = to_extended_list_k Γ' k.
Proof.
  unfold to_extended_list_k.
  generalize (@nil term). induction related as [|d d' Γ Γ' [values types] tail ih] in k |- *;
    intros acc; cbn; [reflexivity|].
  destruct d as [na b A s], d' as [na' b' A' s']. cbn in values |- *.
  rw values. destruct b'; cbn; now rw ih.
Qed.

Theorem positive_argument_block_transport Γ t
    (positive : positive_cstr_arg Σ kn source Γ t) :
  forall Γ', #|Γ| = #|Γ'| -> positive_cstr_arg Σ kn target Γ' t.
Proof.
  induction positive; intros Γ' lengths.
  - apply pos_arg_closed. now rw -(no_block_occ_context kn Γ Γ' ty lengths).
  - destruct (positive_block_lookup ind idecl m) as [body' [counts declared]].
    assert (instance : abstract_ind_instance source = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    rw instance. eapply pos_arg_concl with (idecl := body').
    + now rw -counts.
    + eapply All_impl; [exact a|]. intros arg absent.
      now rw -(no_block_occ_context kn Γ Γ' arg lengths).
    + exact declared.
  - apply pos_arg_let. now apply IHpositive.
  - apply pos_arg_ass.
    + now rw -(no_block_occ_context kn Γ Γ' ty lengths).
    + apply IHpositive. cbn. now rw lengths.
  - eapply pos_arg_red; [|now apply IHpositive].
    exact (positivity_reduction_context Σ Γ Γ' _ _ p).
Qed.

Theorem positive_constructor_block_transport i Γ t
    (positive : positive_cstr Σ kn source i Γ t) :
  forall Γ', #|Γ| = #|Γ'| -> positive_cstr Σ kn target i Γ' t.
Proof.
  induction positive; intros Γ' lengths.
  - assert (instance : abstract_ind_instance source = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    rw instance. apply pos_concl.
    eapply All_impl; [exact a|]. intros arg absent.
    now rw -(no_block_occ_context kn Γ Γ' arg lengths).
  - apply pos_let. now apply IHpositive.
  - apply pos_ass.
    + exact (positive_argument_block_transport _ _ p Γ' lengths).
    + apply IHpositive. cbn. now rw lengths.
Qed.

(** Recomputing the sorts on a constructor telescope does not change
    positivity. Definitions are zeta-reduced on both sides, so the result
    also covers parameters and arguments with local definitions. *)
Theorem positive_constructor_telescope_field_reannotation i Δ Δ'
    (fields : same_positivity_fields Δ Δ') :
  forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
    positive_cstr Σ kn source i Γ (it_mkProd_or_LetIn Δ s t) ->
    positive_cstr Σ kn target i Γ' (it_mkProd_or_LetIn Δ' s' t).
Proof.
  enough (complete : forall n Δ Δ', #|Δ| <= n -> same_positivity_fields Δ Δ' ->
    forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
    positive_cstr Σ kn source i Γ (it_mkProd_or_LetIn Δ s t) ->
    positive_cstr Σ kn target i Γ' (it_mkProd_or_LetIn Δ' s' t)).
  { exact (complete #|Δ| Δ Δ' (Nat.le_refl _) fields). }
  clear Δ Δ' fields. intros n. induction n as [|n ih]; intros Δ Δ' bound related Γ Γ' s s' t lengths positive.
  - destruct Δ; [|cbn in bound; lia]. depelim related.
    exact (positive_constructor_block_transport _ _ _ positive Γ' lengths).
  - destruct Δ using rev_case.
    + depelim related. exact (positive_constructor_block_transport _ _ _ positive Γ' lengths).
    + destruct Δ' using rev_case.
      * pose proof (All2_length related). rw length_app in H. cbn in H. lia.
      * pose proof (reversed := All2_rev _ _ _ _ _ related).
        rw !List.rev_app_distr in reversed. cbn in reversed. depelim reversed.
        destruct p as [values types].
        pose proof (tail := All2_rev _ _ _ _ _ reversed). rw !List.rev_involutive in tail.
        rw !it_mkProd_or_LetIn_app in positive |- *.
        destruct x as [na [b|] A sd], x0 as [na' [b'|] A' sd'];
          cbn in values, types; try discriminate; injection values as <- || idtac;
          try subst A'; cbn in positive |- *; depelim positive.
        -- apply pos_let.
           change (positive_cstr Σ kn target i Γ' (subst [b] 0 (it_mkProd_or_LetIn Δ' s' t))).
           rw subst_it_mkProd_or_LetIn in positive.
           rw (subst_it_mkProd_or_LetIn [b] 0 Δ' s' t).
           rw -(All2_length tail).
           eapply ih; [|exact (same_positivity_fields_subst _ _ _ _ tail)|exact lengths|exact positive].
           rw subst_context_length. rw length_app in bound. cbn in bound. lia.
        -- apply pos_ass.
           ++ exact (positive_argument_block_transport _ _ p Γ' lengths).
           ++ eapply ih; [|exact tail| |exact positive].
              ** rw length_app in bound. cbn in bound. lia.
              ** cbn. now rw lengths.
Qed.

Corollary positive_constructor_telescope_reannotation i Δ Δ'
    (fields : same_context_terms Δ Δ') :
  forall Γ Γ' s s' t, #|Γ| = #|Γ'| ->
    positive_cstr Σ kn source i Γ (it_mkProd_or_LetIn Δ s t) ->
    positive_cstr Σ kn target i Γ' (it_mkProd_or_LetIn Δ' s' t).
Proof.
  apply positive_constructor_telescope_field_reannotation.
  exact (same_context_terms_positivity _ _ fields).
Qed.

Corollary positive_canonical_sort_reannotation i params args params' args' indices s s'
    (parameters : same_context_terms params params')
    (arguments : same_context_terms args args')
    (positive : positive_cstr Σ kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i params args indices s)) :
  positive_cstr Σ kn target i []
    (cstr_canonical (abstract_ind_instance target) kn i params' args' indices s').
Proof.
  unfold cstr_canonical in positive |- *.
  rw -!it_mkProd_or_LetIn_app in positive |- *.
  assert (instance : abstract_ind_instance source = abstract_ind_instance target).
  { unfold abstract_ind_instance. now rw universes. }
  rw -(same_context_terms_variables _ _ _ parameters) -(All2_length arguments) -instance.
  eapply positive_constructor_telescope_reannotation; [|reflexivity|exact positive].
  exact (All2_app _ _ _ _ _ _ _ arguments parameters).
Qed.
Corollary positive_canonical_field_reannotation i params args params' args' indices s s'
    (parameters : same_positivity_fields params params')
    (arguments : same_positivity_fields args args')
    (positive : positive_cstr Σ kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i params args indices s)) :
  positive_cstr Σ kn target i []
    (cstr_canonical (abstract_ind_instance target) kn i params' args' indices s').
Proof.
  unfold cstr_canonical in positive |- *.
  rw -!it_mkProd_or_LetIn_app in positive |- *.
  assert (instance : abstract_ind_instance source = abstract_ind_instance target).
  { unfold abstract_ind_instance. now rw universes. }
  rw -(same_positivity_fields_variables _ _ _ parameters) -(All2_length arguments) -instance.
  eapply positive_constructor_telescope_field_reannotation; [|reflexivity|exact positive].
  exact (All2_app _ _ _ _ _ _ _ arguments parameters).
Qed.
End BlockTransport.

Lemma no_ind_occ_subst kn t σ k
    (values : forallb (no_ind_occ kn) σ) :
  no_ind_occ kn t -> no_ind_occ kn (subst σ k t).
Proof.
  induction t in k |- * using term_forall_list_ind; intros absent;
    cbn in *; autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    repeat (rtoProp; cbn in *; solve_all); try easy.
  - destruct (Nat.leb k n) eqn:above; cbn; [|reflexivity].
    destruct (nth_error σ (n - k)) as [value|] eqn:lookup; cbn; [|reflexivity].
    rw no_ind_occ_lift.
    exact (nth_error_all lookup values).
Qed.

Lemma no_ind_occ_subst_instance kn t u :
  no_ind_occ kn t@[u] = no_ind_occ kn t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map;
    unfold test_predicate, test_branch, test_def in *;
    solve_all; try easy.
  - unfold map_predicate, map_branch. cbn.
    autorewrite with map. rw IHt b. repeat (f_equal; solve_all).
Qed.

Lemma no_block_occ_substitution kn Γ σ t
    (values : forallb (no_block_occ kn Γ) σ)
    (closed : closedn (#|Γ| + #|σ|) t)
    (absent : no_ind_occ kn t) :
  no_block_occ kn Γ (subst σ 0 t).
Proof.
  unfold no_block_occ. apply/andP. split.
  - apply closedn_subst0; [|exact closed].
    eapply forallb_impl; [|exact values]. intros value member.
    unfold no_block_occ. now move/andP=> [present _].
  - apply no_ind_occ_subst; [|exact absent].
    eapply forallb_impl; [|exact values]. intros value member.
    unfold no_block_occ. now move/andP=> [_ present].
Qed.

Lemma no_ind_occ_subst_context kn Γ σ k
    (values : forallb (no_ind_occ kn) σ)
    (absent : test_context (no_ind_occ kn) Γ) :
  test_context (no_ind_occ kn) (subst_context σ k Γ).
Proof.
  revert k absent.
  induction Γ as [|[na [b|] A s] Γ ih]; intros k absent; [reflexivity| |].
  - rw subst_context_snoc. cbn in absent |- *.
    move/andP: absent=> [tail declaration]. apply/andP. split; [now apply ih|].
    move/andP: declaration=> [value ty]. apply/andP. split;
      now apply no_ind_occ_subst.
  - rw subst_context_snoc. cbn in absent |- *.
    move/andP: absent=> [tail declaration]. apply/andP. split; [now apply ih|].
    now apply no_ind_occ_subst.
Qed.

Lemma no_ind_occ_smash_context kn Γ Δ
    (accumulator : test_context (no_ind_occ kn) Γ)
    (fields : test_context (no_ind_occ kn) Δ) :
  test_context (no_ind_occ kn) (smash_context Γ Δ).
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in Γ, accumulator, fields |- *;
    [exact accumulator| |]; cbn in fields |- *;
    move/andP: fields=> [tail declaration].
  - apply ih; [|exact tail].
    apply no_ind_occ_subst_context; [|exact accumulator].
    move/andP: declaration=> [value ty]. cbn in value. cbn. now rw value.
  - apply ih; [|exact tail].
    rw test_context_app. cbn. rw accumulator declaration. reflexivity.
Qed.
