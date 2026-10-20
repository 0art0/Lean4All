(* Distributed under the terms of the MIT license. *)
(** Well-typed terms cannot refer to an inductive name absent from the prefix. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICUnivSubst PCUICContextSubst PCUICCases PCUICEquality
  PCUICTyping PCUICGlobalEnv PCUICWeakeningEnv PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICCacheAbsence
  PCUICPositivityOpenStatements.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma no_ind_occ_subst_reflect kn t σ k :
  no_ind_occ kn (subst σ k t) -> no_ind_occ kn t.
Proof.
  induction t in k |- * using term_forall_list_ind; intros absent;
    cbn in *; autorewrite with map in *;
    unfold test_predicate, test_branch, test_def in *;
    repeat (rtoProp; cbn in *; solve_all); try easy.
Qed.

Lemma no_ind_occ_subst_context_reflect kn Γ σ k :
  test_context (no_ind_occ kn) (subst_context σ k Γ) ->
  test_context (no_ind_occ kn) Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih] in k |- *; intro absent; [reflexivity| |];
    rw subst_context_snoc in absent; cbn in absent |- *;
    move/andP: absent=> [tail declaration]; apply/andP; split.
  - now apply (ih k).
  - move/andP: declaration=> [value ty]. apply/andP; split.
    + eapply no_ind_occ_subst_reflect; exact value.
    + eapply no_ind_occ_subst_reflect; exact ty.
  - now apply (ih k).
  - eapply no_ind_occ_subst_reflect; exact declaration.
Qed.

Lemma no_ind_occ_subst_instance_context kn Γ u :
  test_context (no_ind_occ kn) (subst_instance u Γ) = test_context (no_ind_occ kn) Γ.
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; cbn; [reflexivity| |].
  - change (test_context (no_ind_occ kn) Γ@[u] &&
      (no_ind_occ kn b@[u] && no_ind_occ kn A@[u]) =
      test_context (no_ind_occ kn) Γ && (no_ind_occ kn b && no_ind_occ kn A)).
    now rw ih !no_ind_occ_subst_instance.
  - change (test_context (no_ind_occ kn) Γ@[u] && no_ind_occ kn A@[u] =
      test_context (no_ind_occ kn) Γ && no_ind_occ kn A).
    now rw ih no_ind_occ_subst_instance.
Qed.

Lemma no_ind_occ_context_alpha kn Γ Δ (related : eq_context_upto_names Γ Δ) :
  test_context (no_ind_occ kn) Γ = test_context (no_ind_occ kn) Δ.
Proof.
  induction related; [reflexivity|]. destruct r; cbn; now rw IHrelated.
Qed.

Lemma no_ind_occ_context_names kn names Γ (lengths : #|names| = #|Γ|) :
  test_context (no_ind_occ kn) (map2 set_binder_name names Γ) =
  test_context (no_ind_occ kn) Γ.
Proof.
  induction Γ as [|[na b A s] Γ ih] in names, lengths |- *;
    destruct names; cbn in lengths |- *; try discriminate; [reflexivity|].
  injection lengths as lengths. now rw (ih _ lengths).
Qed.

Lemma no_ind_occ_inst_case_context_reflect kn params u Γ :
  test_context (no_ind_occ kn) (inst_case_context params u Γ) ->
  test_context (no_ind_occ kn) Γ.
Proof.
  unfold inst_case_context. intro absent.
  apply no_ind_occ_subst_context_reflect in absent.
  now rw no_ind_occ_subst_instance_context in absent.
Qed.

Lemma no_ind_occ_named_case_context_reflect kn params u Γ Δ
    (related : eq_context_upto_names Γ Δ) :
  test_context (no_ind_occ kn)
    (map2 set_binder_name (forget_types Γ) (inst_case_context params u Δ)) ->
  test_context (no_ind_occ kn) Γ.
Proof.
  intro absent.
  assert (lengths : #|forget_types Γ| = #|inst_case_context params u Δ|).
  { rw length_map inst_case_context_length. exact (All2_length related). }
  rw (no_ind_occ_context_names kn _ _ lengths) in absent.
  apply no_ind_occ_inst_case_context_reflect in absent.
  now rw -(no_ind_occ_context_alpha kn Γ Δ related) in absent.
Qed.

Lemma fresh_inductive_name {Σ : global_env} kn ind md id
    (fresh : fresh_global kn Σ.(declarations))
    (declared : declared_inductive Σ ind md id) :
  negb (kn == ind.(inductive_mind)).
Proof.
  apply/negP. intro same. apply eqb_eq in same.
  eapply Forall_forall in fresh; [|exact declared.p1].
  cbn in fresh. exact (fresh (eq_sym same)).
Qed.

Lemma ctx_inst_fresh_absent {cf : checker_flags} {Σ : global_env_ext}
    kn Γ args Δ (fresh : fresh_global kn Σ.1.(declarations))
    (inputs : ctx_inst (Prop_conj typing
      (fun Σ Γ t T => fresh_global kn Σ.1.(declarations) -> no_ind_occ kn t) Σ) Γ args Δ) :
  forallb (no_ind_occ kn) args.
Proof.
  induction inputs as [|na s A a args Δ [typed absent] inputs ih|na s b A args Δ inputs ih];
    cbn; [reflexivity| |exact ih].
  now rw (absent fresh) ih.
Qed.

Lemma local_env_fresh_absent {Σ : global_env_ext} kn Γ
    (fresh : fresh_global kn Σ.1.(declarations))
    (local : All_local_env (fun Γ j => fresh_global kn Σ.1.(declarations) ->
      lift_wfb_term (no_ind_occ kn) j) Γ) :
  test_context (no_ind_occ kn) Γ.
Proof.
  induction local as [|Γ na s A local ih data|Γ na s b A local ih data];
    cbn; [reflexivity| |]; rw ih; specialize (data fresh); exact data.
Qed.

Lemma typing_fresh_absence {cf : checker_flags} kn :
  env_prop (fun Σ Γ t T => fresh_global kn Σ.1.(declarations) -> no_ind_occ kn t)
    (fun Σ Γ j => fresh_global kn Σ.1.(declarations) -> lift_wfb_term (no_ind_occ kn) j)
    (fun Σ Γ => fresh_global kn Σ.1.(declarations) -> test_context (no_ind_occ kn) Γ).
Proof.
  apply typing_ind_env; intros * wfΣ Γ wfΓ *; intros;
    unfold lift_wfb_term in *; cbn in *;
    repeat match goal with
    | h : fresh_global kn ?decls -> _, fresh : fresh_global kn ?decls |- _ =>
      specialize (h fresh)
    end; try solve [intuition auto].
  - destruct X as (term_conj & s & [typed_ty absent_ty] & conditions).
    specialize (absent_ty H). apply/andP. split; [|exact absent_ty].
    destruct j_term as [tm|]; cbn in term_conj |- *; [exact (term_conj.2 H)|reflexivity].
  - eapply local_env_fresh_absent; eassumption.
  - rtoProp. intuition auto.
  - apply/andP. split.
    + eapply fresh_inductive_name; eassumption.
    + eapply ctx_inst_fresh_absent; eassumption.
  - apply/andP. split.
    + eapply fresh_inductive_name; [eassumption|exact isdecl.p1].
    + eapply ctx_inst_fresh_absent; eassumption.
  - pose proof (arguments := ctx_inst_fresh_absent kn Γ _ _ H14 X2).
    rw forallb_app in arguments. move/andP: arguments=> [parameters indices_absent].
    assert (branches : forallb (fun br => no_ind_occ kn br.(bbody)) brs).
    { apply All_forallb. eapply All2i_All_right; [exact X4|].
      intros idx cd br [alpha [context [[typed_body absent_body] typed_result]]].
      exact (absent_body H14). }
    rw parameters branches H7 H3.
    now rw (fresh_inductive_name kn ci mdecl idecl H14 isdecl).
  - rw H1.
    now rw (fresh_inductive_name kn p.(proj_ind) mdecl idecl H5 isdecl.p1.p1).
  - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
    specialize (a0 H3); specialize (b H3); cbn in a0, b;
    move/andP: b=> [body ty]; unfold test_def; apply/andP; split; assumption.
  - solve_all. unfold on_def_type in a0; unfold on_def_body in b;
    specialize (a0 H3); specialize (b H3); cbn in a0, b;
    move/andP: b=> [body ty]; unfold test_def; apply/andP; split; assumption.
Qed.

Theorem typing_subject_fresh_absent {cf : checker_flags} {Σ : global_env_ext}
    kn Γ t T (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (typed : typing Σ Γ t T) : no_ind_occ kn t.
Proof.
  exact (env_prop_typing (typing_fresh_absence kn) Σ w Γ t T typed fresh).
Qed.

Theorem typing_context_fresh_absent {cf : checker_flags} {Σ : global_env_ext}
    kn Γ (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (local : wf_local Σ Γ) : test_context (no_ind_occ kn) Γ.
Proof.
  exact (env_prop_wf_local (typing_fresh_absence kn) Σ w Γ local fresh).
Qed.

Lemma context_test_bodies_absent kn Γ (absent : test_context (no_ind_occ kn) Γ) :
  context_bodies_absent kn Γ.
Proof.
  intros n d b lookup body. induction Γ as [|head Γ ih] in n, lookup, absent |- *;
    destruct n; cbn in lookup; try discriminate;
    cbn in absent; move/andP: absent=> [tail declaration].
  - injection lookup as <-. unfold test_decl in declaration. rw body in declaration.
    now move/andP: declaration=> [value _].
  - exact (ih tail n lookup).
Qed.

Theorem typing_context_bodies_fresh_absent {cf : checker_flags} {Σ : global_env_ext}
    kn Γ (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (local : wf_local Σ Γ) : context_bodies_absent kn Γ.
Proof.
  apply context_test_bodies_absent.
  exact (typing_context_fresh_absent kn Γ w fresh local).
Qed.

Theorem declared_constant_body_fresh_absent {cf : checker_flags} {Σ : global_env}
    kn (w : wf Σ) (fresh : fresh_global kn Σ.(declarations)) c d b
    (declared : declared_constant Σ c d) (body : d.(cst_body) = Some b) :
  no_ind_occ kn b.
Proof.
  pose proof (on_declared_constant w declared) as checked.
  unfold on_constant_decl in checked. rw body in checked. cbn in checked.
  exact (typing_subject_fresh_absent (Σ := (Σ, cst_universes d)) kn [] b _ w fresh checked.1).
Qed.

Theorem inductive_extension_constant_bodies_absent {cf : checker_flags}
    (Σ : global_env) kn md (w : wf Σ) (fresh : fresh_global kn Σ.(declarations)) :
  forall c d b, declared_constant (add_global_decl Σ (kn, InductiveDecl md)) c d ->
    d.(cst_body) = Some b -> no_ind_occ kn b.
Proof.
  intros c d b declared body. destruct declared as [same|declared]; [discriminate same|].
  exact (declared_constant_body_fresh_absent kn w fresh c d b declared body).
Qed.
