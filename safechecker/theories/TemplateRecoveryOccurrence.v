(* Distributed under the terms of the MIT license. *)
(** Occurrence invariants for the subjects returned by annotation recovery. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst
  PCUICUnivSubst PCUICConversionBoundary PCUICGlobalEnv PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICFreshAbsence PCUICPositivityPreservation
  PCUICEqualityDec PCUICSafeConversion TemplateAnnotationSearch TemplateElaborationCompleteness TemplateGlobalApplicationCompleteness TemplateGlobalHeadCompleteness TemplateCaseTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma no_ind_occ_extended_list kn Δ k :
  forallb (no_ind_occ kn) (to_extended_list_k Δ k).
Proof.
  unfold to_extended_list_k.
  enough (all : forall Δ k acc, forallb (no_ind_occ kn) acc ->
    forallb (no_ind_occ kn) (reln acc k Δ)) by now apply all.
  clear Δ k. intros Δ. induction Δ as [|[na [b|] A sd] Δ ih]; intros k acc absent;
    cbn; [exact absent| |]; rw Nat.add_1_r; apply ih; cbn; exact absent.
Qed.

Lemma no_ind_occ_annotated_lambda kn Δ T s t
    (fields : test_context (no_ind_occ kn) Δ) (body : no_ind_occ kn t) :
  no_ind_occ kn (it_mkLambda_or_LetIn Δ T s t).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in T, s, t, fields, body |- *.
  - exact body.
  - rw it_mkLambda_or_LetIn_cons. apply ih.
    + cbn in fields. now move/andP: fields=> [tail _].
    + cbn in fields |- *. move/andP: fields=> [_ /andP [value ty]]. cbn in value, ty. now rw value ty body.
  - rw it_mkLambda_or_LetIn_cons. apply ih.
    + cbn in fields. now move/andP: fields=> [tail _].
    + cbn in fields |- *. move/andP: fields=> [_ ty]. cbn in ty. now rw ty body.
Qed.

Lemma no_ind_occ_annotated_apps kn f apps :
  no_ind_occ kn (mkApps f apps) = no_ind_occ kn f && forallb (fun a => no_ind_occ kn a.(aa_arg)) apps.
Proof.
  induction apps as [|a apps ih] in f |- *; cbn; [now rw andb_true_r|].
  rw ih. destruct a; cbn. now rw andb_assoc.
Qed.

(** These contexts come from completed declarations in the fresh prefix,
    rather than from the type inferred for a term being reconstructed. *)
Lemma prefix_inductive_telescope_absent {cf : checker_flags} {Σ : global_env_ext}
    kn ind md id u (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (declared : declared_inductive Σ ind md id) :
  test_context (no_ind_occ kn) (ind_telescope md id u).
Proof.
  unfold ind_telescope. rw no_ind_occ_subst_instance_context.
  exact (typing_context_fresh_absent (Σ := (Σ.1, md.(ind_universes))) kn _ w fresh
    (conv_boundary_ind_telescope_decl (wfΣ := w) declared)).
Qed.

Lemma prefix_constructor_telescope_absent {cf : checker_flags} {Σ : global_env_ext}
    kn ind k md id cd u (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (declared : declared_constructor Σ (ind, k) md id cd) :
  test_context (no_ind_occ kn) (cstr_telescope ind md cd u).
Proof.
  unfold cstr_telescope. rw test_context_app !no_ind_occ_subst_instance_context -test_context_app.
  exact (typing_context_fresh_absent (Σ := (Σ.1, md.(ind_universes))) kn _ w fresh
    (conv_boundary_cstr_telescope_decl (wfΣ := w) declared)).
Qed.

Lemma extended_inductive_telescope_absent {cf : checker_flags} {Σ : global_env}
    kn block ind md id u (w : wf Σ) (fresh : fresh_global kn Σ.(declarations))
    (different : negb (kn == ind.(inductive_mind)))
    (declared : declared_inductive (add_global_decl Σ (kn, InductiveDecl block)) ind md id) :
  test_context (no_ind_occ kn) (ind_telescope md id u).
Proof.
  destruct declared as [[same|old] body].
  - injection same as name blocks. rw name eqb_refl in different. discriminate.
  - exact (prefix_inductive_telescope_absent (Σ := (Σ, md.(ind_universes)))
      kn ind md id u w fresh (conj old body)).
Qed.

Lemma extended_constructor_telescope_absent {cf : checker_flags} {Σ : global_env}
    kn block ind k md id cd u (w : wf Σ) (fresh : fresh_global kn Σ.(declarations))
    (different : negb (kn == ind.(inductive_mind)))
    (declared : declared_constructor (add_global_decl Σ (kn, InductiveDecl block)) (ind, k) md id cd) :
  test_context (no_ind_occ kn) (cstr_telescope ind md cd u).
Proof.
  destruct declared as [[[same|old] body] constructor].
  - injection same as name blocks. rw name eqb_refl in different. discriminate.
  - exact (prefix_constructor_telescope_absent (Σ := (Σ, md.(ind_universes)))
      kn ind k md id cd u w fresh (conj (conj old body) constructor)).
Qed.

Section SearchOccurrences.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ)
  (normalize : annotation_normalization_function (Σ := Σ)) (budget head : nat).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition recovery_preserves_absence kn :=
  forall Γ hw raw result, infer Γ hw raw = Some result ->
    template_no_ind_occ kn raw -> no_ind_occ kn result.π1.

Lemma argument_subjects_absent kn Γ hw raws args
    (preserves : recovery_preserves_absence kn)
    (subjects : All2 (inferred_argument_subject infer Γ hw) raws args)
    (absent : forallb (template_no_ind_occ kn) raws) :
  forallb (no_ind_occ kn) args.
Proof.
  induction subjects as [|raw arg raws args [found [success same]] subjects ih]; cbn; [reflexivity|].
  cbn in absent. move/andP: absent=> [first rest].
  rw -same (preserves _ _ _ _ success first) (ih rest). reflexivity.
Qed.

Lemma walk_arguments_absent kn fuel Γ hw tel hwt raws result
    (preserves : recovery_preserves_absence kn)
    (absent : forallb (template_no_ind_occ kn) raws)
    (success : walk_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
      infer fuel Γ hw tel hwt raws = Some result) :
  forallb (no_ind_occ kn) result.π1.
Proof.
  exact (argument_subjects_absent kn Γ hw _ _ preserves
    (walk_arguments_subjects w inj norm comparison normalize budget head
      infer fuel Γ hw tel hwt raws result success) absent).
Qed.

Lemma apply_arguments_absent kn Γ hw rawf initial raws result
    (preserves : recovery_preserves_absence kn)
    (head_absent : no_ind_occ kn initial.π1)
    (args_absent : forallb (template_no_ind_occ kn) raws)
    (success : apply_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
      infer Γ hw rawf initial raws = Some result) :
  no_ind_occ kn result.π1.
Proof.
  destruct (apply_arguments_subjects w inj norm comparison normalize budget head infer
    Γ hw rawf initial raws result success) as [apps [shape subjects]].
  rw shape no_ind_occ_annotated_apps head_absent. cbn.
  rw -forallb_map. exact (argument_subjects_absent kn Γ hw _ _ preserves subjects args_absent).
Qed.

Lemma expose_sort_retains_subject {Γ raw}
    (inferred : inferred_term (Σ := Σ) Γ raw)
    (sorted : sorted_term (Σ := Σ) Γ raw)
    (success : expose_sort (sq w) (sq inj) normalize head inferred = Some sorted) :
  sorted.π1 = inferred.π1.
Proof.
  destruct inferred as [t [A hpf]]. unfold expose_sort in success.
  destruct (expose_type_head (sq w) (sq inj) normalize head Γ A
    (is_type_of_typing (sq w) (map_squash fst hpf))) as [[u exposed]|]; [|discriminate].
  destruct u; try discriminate. injection success as same. subst sorted. reflexivity.
Qed.

Lemma saturated_application_absent kn Γ hw rawf raws result
    (preserves : recovery_preserves_absence kn)
    (absent : template_no_ind_occ kn (Ast.mkApps rawf raws))
    (success : infer_saturated_application (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw rawf raws = Some result) :
  no_ind_occ kn result.π1.
Proof.
  rw template_no_ind_occ_mkApps in absent. move/andP: absent=> [hf ha].
  destruct rawf; try discriminate success.
  - cbn [infer_saturated_application] in success.
    destruct (from_some_result _ _ result success) as [[md id] [lookup accepted]].
    cbn [fst snd] in accepted.
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
    match type of accepted with
    | context [walk_arguments _ _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?raws] =>
      destruct (walk_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
        infer fuel Γ hw tel hwt raws) as [[args hargs]|] eqn:walk;
      [pose proof (noargs := walk_arguments_absent kn fuel Γ hw tel hwt raws
        (existT _ args hargs) preserves ha walk)|]
    end; [|discriminate accepted].
    injection accepted as same. subst result. cbn in hf |- *. now rw hf noargs.
  - cbn [infer_saturated_application] in success.
    destruct (from_some_result _ _ result success) as [[[md id] cd] [lookup accepted]].
    cbn [fst snd] in accepted.
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
    match type of accepted with
    | context [walk_arguments _ _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?raws] =>
      destruct (walk_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
        infer fuel Γ hw tel hwt raws) as [[args hargs]|] eqn:walk;
      [pose proof (noargs := walk_arguments_absent kn fuel Γ hw tel hwt raws
        (existT _ args hargs) preserves ha walk)|]
    end; [|discriminate accepted].
    injection accepted as same. subst result. cbn in hf |- *. now rw hf noargs.
Qed.

Lemma inductive_eta_absent kn Γ hw ind u result
    (fields : forall md id, declared_inductive Σ ind md id ->
      test_context (no_ind_occ kn) (ind_telescope md id u))
    (different : negb (kn == ind.(inductive_mind)))
    (success : infer_inductive_head (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw ind u = Some result) :
  no_ind_occ kn result.π1.
Proof.
  unfold infer_inductive_head in success.
  destruct (from_some_result _ _ result success) as [[md id] [lookup accepted]].
  cbn [fst snd] in accepted.
  assert (declared : declared_inductive Σ ind md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
  match type of accepted with
  | context [walk_arguments _ _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?raws] =>
    destruct (walk_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
      infer fuel Γ hw tel hwt raws) as [[args hargs]|]; [|discriminate accepted]
  end.
  destruct (computable_eq_dec args (to_extended_list (ind_telescope md id u)));
    [|discriminate accepted].
  injection accepted as same. subst result. cbn.
  apply no_ind_occ_annotated_lambda; [exact (fields md id declared)|].
  cbn. rw different. apply no_ind_occ_extended_list.
Qed.

Lemma constructor_eta_absent kn Γ hw ind k u result
    (fields : forall md id cd, declared_constructor Σ (ind, k) md id cd ->
      test_context (no_ind_occ kn) (cstr_telescope ind md cd u))
    (different : negb (kn == ind.(inductive_mind)))
    (success : infer_constructor_head (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw ind k u = Some result) :
  no_ind_occ kn result.π1.
Proof.
  unfold infer_constructor_head in success.
  destruct (from_some_result _ _ result success) as [[[md id] cd] [lookup accepted]].
  cbn [fst snd] in accepted.
  assert (declared : declared_constructor Σ (ind, k) md id cd).
  { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
  match type of accepted with
  | context [walk_arguments _ _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?raws] =>
    destruct (walk_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
      infer fuel Γ hw tel hwt raws) as [[args hargs]|]; [|discriminate accepted]
  end.
  destruct (computable_eq_dec args (to_extended_list (cstr_telescope ind md cd u)));
    [|discriminate accepted].
  injection accepted as same. subst result. cbn.
  apply no_ind_occ_annotated_lambda; [exact (fields md id cd declared)|].
  cbn. rw different. apply no_ind_occ_extended_list.
Qed.

Lemma application_search_absent kn Γ hw rawf raws result
    (preserves : recovery_preserves_absence kn)
    (absent : template_no_ind_occ kn (Ast.tApp rawf raws))
    (success : infer_application (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw rawf raws = Some result) :
  no_ind_occ kn result.π1.
Proof.
  cbn in absent. move/andP: absent=> [hf ha].
  unfold infer_application in success.
  destruct (when_verified_result _ _ _ success) as [canonical accepted].
  destruct raws as [|raw raws]; [discriminate accepted|].
  destruct (infer_saturated_application (sq w) (sq inj) (sq norm) (sq comparison)
    normalize budget head infer Γ hw rawf (raw :: raws)) as [[t [A hpf]]|] eqn:saturated.
  - injection accepted as same. subst result. cbn.
    apply (saturated_application_absent kn Γ hw rawf (raw :: raws)
      (existT _ t (existT _ A hpf)) preserves); [|exact saturated].
    rw template_no_ind_occ_mkApps. now rw hf ha.
  - destruct (infer Γ hw rawf) as [initial|] eqn:found; [|discriminate accepted].
    destruct (apply_arguments (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw rawf initial (raw :: raws))
      as [[t [A hpf]]|] eqn:applied; [|discriminate accepted].
    injection accepted as same. subst result. cbn.
    exact (apply_arguments_absent kn Γ hw rawf initial (raw :: raws)
      (existT _ t (existT _ A hpf)) preserves (preserves _ _ _ _ found hf) ha applied).
Qed.

Lemma projection_search_absent kn Γ hw p rawc result
    (preserves : recovery_preserves_absence kn)
    (absent : template_no_ind_occ kn (Ast.tProj p rawc))
    (success : infer_projection (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw p rawc = Some result) :
  no_ind_occ kn result.π1.
Proof.
  cbn in absent. move/andP: absent=> [hp hc].
  unfold infer_projection in success.
  destruct (from_some_result _ _ result success) as [[[[md id] cd] pd] [lookup accepted]].
  cbn [fst snd] in accepted.
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)); [|discriminate accepted].
  destruct (infer Γ hw rawc) as [[c [I hpf]]|] eqn:found; [|discriminate accepted].
  destruct (expose_type_head (sq w) (sq inj) normalize head Γ I
    (is_type_of_typing (sq w) (map_squash fst hpf))) as [[h exposed]|]; [|discriminate accepted].
  destruct h; try discriminate accepted.
  destruct (computable_eq_dec ind p.(proj_ind)); [|discriminate accepted].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) ui); [|discriminate accepted].
  destruct (Nat.eq_dec #|args| md.(ind_npars)); [|discriminate accepted].
  match type of accepted with context [argument_certificates ?w ?hargs] =>
    destruct (argument_certificates w hargs) as [certificates|]; [|discriminate accepted]
  end.
  match type of accepted with
  | context [check_argument_certificates _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?args ?certs] =>
    destruct (check_argument_certificates (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head fuel Γ hw tel hwt args certs); [|discriminate accepted]
  end.
  injection accepted as same. subst result. cbn. rw hp. cbn.
  exact (preserves _ _ _ _ found hc).
Qed.

Lemma typed_branches_absent kn Γ hw ci md id p ptm i cds raws certs sorter result
    (preserves : recovery_preserves_absence kn)
    (absent : forallb (fun br => template_no_ind_occ kn br.(Ast.bbody)) raws)
    (success : recover_typed_branches (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw ci md id p ptm i cds raws certs sorter = Some result) :
  forallb (fun br => no_ind_occ kn br.(bbody)) result.π1.
Proof.
  induction cds as [|cd cds ih] in i, raws, certs, result, absent, success |- *.
  - destruct raws; [|discriminate success]. injection success as same. subst result. reflexivity.
  - destruct raws as [|raw raws]; [discriminate success|].
    cbn [recover_typed_branches] in success.
    destruct (split_case_certificates cd cds certs) as [rule rest].
    match type of success with context [computable_eq_dec ?a ?b] =>
      destruct (computable_eq_dec a b); [|discriminate success]
    end.
    match type of success with context [context_names_dec ?a ?b] =>
      destruct (context_names_dec a b); [|discriminate success]
    end.
    match type of success with context [sorter ?i ?cd ?br ?names ?hw] =>
      destruct (sorter i cd br names hw); [|discriminate success]
    end.
    match type of success with context [infer ?Γ ?hw ?raw] =>
      destruct (infer Γ hw raw) as [[body [A hpf]]|] eqn:found; [|discriminate success]
    end.
    match type of success with context [check_metadata_inferred _ _ _ _ _ _ _ ?typed ?term] =>
      destruct (check_metadata_inferred (sq w) (sq inj) (sq norm) (sq comparison)
        normalize budget head typed term); [|discriminate success]
    end.
    destruct (recover_typed_branches (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw ci md id p ptm (S i) cds raws rest sorter)
      as [[brs hbrs]|] eqn:tail; [|discriminate success].
    injection success as same. subst result. cbn in absent |- *.
    move/andP: absent=> [first rest_absent]. apply/andP. split.
    + exact (preserves _ _ _ _ found first).
    + exact (ih _ _ _ _ rest_absent tail).
Qed.

Lemma case_search_absent kn Γ hw ci rawp rawc rawbrs result
    (preserves : recovery_preserves_absence kn)
    (absent : template_no_ind_occ kn (Ast.tCase ci rawp rawc rawbrs))
    (success : infer_case (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw ci rawp rawc rawbrs = Some result) :
  no_ind_occ kn result.π1.
Proof.
  cbn in absent.
  move/andP: absent=> [/andP [/andP [/andP [hn hp] hr] hc] hb].
  unfold infer_case in success.
  destruct (from_some_result _ _ result success) as [[md id] [lookup accepted]].
  cbn [fst snd] in accepted.
  destruct (infer Γ hw rawc) as [[c [I hpf]]|] eqn:c_found; [|discriminate accepted].
  destruct (expose_type_head (sq w) (sq inj) normalize head Γ I
    (is_type_of_typing (sq w) (map_squash fst hpf))) as [[h exposed]|]; [|discriminate accepted].
  destruct h; try discriminate accepted.
  destruct (computable_eq_dec ind ci.(ci_ind)); [|discriminate accepted].
  match type of accepted with context [argument_certificates ?w ?args] =>
    destruct (argument_certificates w args); [|discriminate accepted]
  end.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) rawp.(Ast.puinst)); [|discriminate accepted].
  match type of accepted with
  | context [walk_arguments _ _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?raws] =>
    destruct (walk_arguments (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head
      infer fuel Γ hw tel hwt raws) as [[params hparams]|] eqn:walk;
    [pose proof (parameters_absent := walk_arguments_absent kn fuel Γ hw tel hwt raws
      (existT _ params hparams) preserves hp walk)|]
  end; [|discriminate accepted].
  match type of accepted with context [computable_eq_dec ?a ?b] =>
    destruct (computable_eq_dec a b); [|discriminate accepted]
  end.
  match type of accepted with context [context_names_dec ?a ?b] =>
    destruct (context_names_dec a b); [|discriminate accepted]
  end.
  match type of accepted with
  | context [certify_predicate_context _ _ _ _ _ _ _ ?Γ ?hw ?ind ?md ?id ?u ?params ?cache ?hd ?hu ?hp ?names] =>
    destruct (certify_predicate_context (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head Γ hw ind md id u params cache hd hu hp names);
      [|discriminate accepted]
  end.
  match type of accepted with context [infer ?Γ ?hw ?raw] =>
    destruct (infer Γ hw raw) as [ret_inferred|] eqn:ret_found; [|discriminate accepted]
  end.
  destruct (expose_sort (sq w) (sq inj) normalize head ret_inferred)
    as [[ret [ps hpret]]|] eqn:ret_exposed; [|discriminate accepted].
  pose proof (ret_same := expose_sort_retains_subject ret_inferred
    (existT _ ret (existT _ ps hpret)) ret_exposed).
  match type of accepted with context [check_case_shape ?ci ?p ?md ?id] =>
    destruct (check_case_shape ci p md id); [|discriminate accepted]
  end.
  match type of accepted with context [argument_certificates ?w ?args] =>
    destruct (argument_certificates w args); [|discriminate accepted]
  end.
  match type of accepted with
  | context [check_argument_certificates _ _ _ _ _ _ _ ?fuel ?Γ ?hw ?tel ?hwt ?args ?certs] =>
    destruct (check_argument_certificates (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head fuel Γ hw tel hwt args certs); [|discriminate accepted]
  end.
  match type of accepted with context [check_metadata_inferred _ _ _ _ _ _ _ ?typed ?term] =>
    destruct (check_metadata_inferred (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head typed term); [|discriminate accepted]
  end.
  match type of accepted with
  | context [recover_typed_branches _ _ _ _ _ _ _ _ ?Γ ?hw ?ci ?md ?id ?p ?ptm ?i ?cds ?raws ?certs ?sorter] =>
    destruct (recover_typed_branches (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw ci md id p ptm i cds raws certs sorter)
      as [[brs hbrs]|] eqn:branches;
    [pose proof (branches_absent := typed_branches_absent kn Γ hw ci md id p ptm i cds raws
      certs sorter (existT _ brs hbrs) preserves hb branches)|]
  end; [|discriminate accepted].
  match type of accepted with context [decide_reflected ?test] =>
    destruct (decide_reflected test); [|discriminate accepted]
  end.
  injection accepted as same. subst result. cbn.
  cbn in ret_same.
  rw hn parameters_absent branches_absent ret_same
    (preserves _ _ _ _ ret_found hr) (preserves _ _ _ _ c_found hc).
  reflexivity.
Qed.

Lemma recovered_definition_types_absent kn Γ hw raws result
    (preserves : recovery_preserves_absence kn)
    (absent : forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.dtype)) raws)
    (success : recover_definition_types (sq w) (sq inj) normalize head infer Γ hw raws = Some result) :
  forallb (fun d => no_ind_occ kn d.(dtype)) result.π1.
Proof.
  induction raws as [|raw raws ih] in result, absent, success |- *.
  - injection success as same. subst result. reflexivity.
  - cbn [recover_definition_types] in success.
    destruct (infer Γ hw raw.(TemplateBasicAst.dtype)) as [inferred|] eqn:found;
      [|discriminate success].
    destruct (expose_sort (sq w) (sq inj) normalize head inferred)
      as [[A [s hA]]|] eqn:exposed; [|discriminate success].
    pose proof (retained := expose_sort_retains_subject inferred (existT _ A (existT _ s hA)) exposed).
    cbn in retained.
    match type of success with context [Classes.eq_dec ?a ?b] =>
      destruct (Classes.eq_dec a b); [|discriminate success]
    end.
    destruct (recover_definition_types (sq w) (sq inj) normalize head infer Γ hw raws) as [[ds hds]|] eqn:tail;
      [|discriminate success].
    injection success as same. subst result. cbn in absent |- *.
    move/andP: absent=> [first rest].
    rw retained (preserves _ _ _ _ found first) (ih _ rest eq_refl). reflexivity.
Qed.

Lemma recovered_definition_bodies_absent kn Γ hw Ξ hwΞ raws ds types typed result
    (preserves : recovery_preserves_absence kn)
    (types_absent : forallb (fun d => no_ind_occ kn d.(dtype)) ds)
    (bodies_absent : forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.dbody)) raws)
    (success : recover_definition_bodies (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw Ξ hwΞ raws ds types typed = Some result) :
  forallb (test_def (no_ind_occ kn) (no_ind_occ kn)) result.π1.
Proof.
  induction ds as [|d ds ih] in raws, types, typed, result, types_absent, bodies_absent, success |- *.
  - destruct raws; [|discriminate success]. injection success as same. subst result. reflexivity.
  - destruct raws as [|raw raws]; [discriminate success|].
    cbn [recover_definition_bodies] in success.
    destruct (infer (Γ ,,, Ξ) hwΞ raw.(TemplateBasicAst.dbody))
      as [[body [A hpf]]|] eqn:found; [|discriminate success].
    match type of success with context [check_metadata_inferred _ _ _ _ _ _ _ ?typed ?term] =>
      destruct (check_metadata_inferred (sq w) (sq inj) (sq norm) (sq comparison)
        normalize budget head typed term); [|discriminate success]
    end.
    match type of success with
    | context [recover_definition_bodies _ _ _ _ _ _ _ _ ?Γ ?hw ?Ξ ?hwΞ ?raws ?ds ?types ?typed] =>
      destruct (recover_definition_bodies (sq w) (sq inj) (sq norm) (sq comparison)
        normalize budget head infer Γ hw Ξ hwΞ raws ds types typed)
        as [[out hout]|] eqn:tail; [|discriminate success]
    end.
    injection success as same. subst result. cbn in types_absent, bodies_absent |- *.
    move/andP: types_absent=> [first_type rest_types].
    move/andP: bodies_absent=> [first_body rest_bodies].
    unfold test_def. cbn. rw first_type (preserves _ _ _ _ found first_body).
    exact (ih _ _ _ _ rest_types rest_bodies tail).
Qed.

Lemma recursive_search_absent kn guard Γ hw kind raws n result
    (preserves : recovery_preserves_absence kn)
    (absent : forallb (TemplateBasicAst.test_def (template_no_ind_occ kn) (template_no_ind_occ kn)) raws)
    (success : infer_recursive (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer guard Γ hw kind raws n = Some result) :
  no_ind_occ kn result.π1.
Proof.
  assert (types_absent : forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.dtype)) raws).
  { eapply forallb_impl; [|exact absent]. intros d member. now move/andP=> [ty body]. }
  assert (bodies_absent : forallb (fun d => template_no_ind_occ kn d.(TemplateBasicAst.dbody)) raws).
  { eapply forallb_impl; [|exact absent]. intros d member. now move/andP=> [ty body]. }
  unfold infer_recursive in success.
  destruct (recover_definition_types (sq w) (sq inj) normalize head infer Γ hw raws) as [[ds hds]|] eqn:types;
    [|discriminate success].
  pose proof (no_types := recovered_definition_types_absent kn Γ hw raws
    (existT _ ds hds) preserves types_absent types).
  match type of success with
  | context [recover_definition_bodies _ _ _ _ _ _ _ _ ?Γ ?hw ?Ξ ?hwΞ ?raws ?ds ?types ?typed] =>
    destruct (recover_definition_bodies (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head infer Γ hw Ξ hwΞ raws ds types typed)
      as [[out hout]|] eqn:bodies;
    [pose proof (no_defs := recovered_definition_bodies_absent kn Γ hw Ξ hwΞ raws ds types typed
      (existT _ out hout) preserves no_types bodies_absent bodies)|]
  end; [|discriminate success].
  destruct (guard kind Γ out); [|discriminate success].
  destruct (from_some_result _ _ result success) as [d [lookup accepted]].
  destruct kind;
    destruct (when_verified_result _ _ _ accepted) as [valid answer];
    injection answer as same; subst result; exact no_defs.
Qed.
End SearchOccurrences.


Definition recovery_telescopes_absent (Σ : global_env_ext) kn : Prop :=
  (forall ind md id u, declared_inductive Σ ind md id ->
    negb (kn == ind.(inductive_mind)) ->
    test_context (no_ind_occ kn) (ind_telescope md id u)) /\
  (forall ind k md id cd u, declared_constructor Σ (ind, k) md id cd ->
    negb (kn == ind.(inductive_mind)) ->
    test_context (no_ind_occ kn) (cstr_telescope ind md cd u)).

Lemma arities_recovery_telescopes_absent {cf : checker_flags} (Σ : global_env_ext)
    kn block (w : wf Σ) (fresh : fresh_global kn Σ.1.(declarations)) :
  recovery_telescopes_absent (arities_env Σ kn block) kn.
Proof.
  split.
  - intros ind md id u declared different.
    exact (extended_inductive_telescope_absent kn (arities_decl block) ind md id u
      w fresh different declared).
  - intros ind k md id cd u declared different.
    exact (extended_constructor_telescope_absent kn (arities_decl block) ind k md id cd u
      w fresh different declared).
Qed.

Section InferenceOccurrences.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ)
  (normalize : annotation_normalization_function (Σ := Σ)) (budget head : nat)
  (guard : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template (sq w) (sq inj) (sq norm) (sq comparison) normalize budget head guard).

Theorem inference_preserves_absence kn (metadata : recovery_telescopes_absent Σ kn) fuel :
  recovery_preserves_absence (search fuel) kn.
Proof.
  destruct metadata as [ind_fields cstr_fields].
  induction fuel as [|fuel ih]; unfold recovery_preserves_absence in *;
    intros Γ hw raw result success absent; [discriminate success|].
  destruct raw as [n|var|ev eargs|s0|rawt kind rawA|na rawA rawB|na rawA rawb|
    na rawb rawA rawbody|rawf rawargs|c u|ind u|ind k u|ci rawp rawc rawbrs|
    p rawc|ds n|ds n|i|f|str|u arr def ty];
    cbn [infer_template] in success; try discriminate success; cbn in absent.
  - destruct (from_some_result _ _ result success) as [d [lookup accepted]].
    match type of accepted with context [reduced_principal_type ?w ?inj ?Γ ?t ?T ?typed] =>
      destruct (reduced_principal_type w inj Γ t T typed) as [A hA]
    end.
    injection accepted as same. subst result. reflexivity.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s0))); [|discriminate success].
    injection success as same. subst result. reflexivity.
  - move/andP: absent=> [ht hA].
    destruct (search fuel Γ hw rawA) as [inferredA|]; [|discriminate success].
    destruct (expose_sort (sq w) (sq inj) normalize head inferredA) as [[A [sA hpA]]|];
      [|discriminate success].
    destruct (search fuel Γ hw rawt) as [inferredt|] eqn:found; [|discriminate success].
    match type of success with context [check_inferred _ _ _ _ _ _ _ ?sorted ?inferred] =>
      destruct (check_inferred (sq w) (sq inj) (sq norm) (sq comparison)
        normalize budget head sorted inferred) as [[t hpt]|] eqn:checked;
      [pose proof (retained := check_inferred_retains_subject w inj norm comparison normalize budget head
        sorted inferred (existT _ t hpt) checked)|]
    end; [|discriminate success].
    injection success as same. subst result. cbn in retained |- *. rw retained. exact (ih _ _ _ _ found ht).
  - move/andP: absent=> [hA hB].
    destruct (search fuel Γ hw rawA) as [inferredA|] eqn:foundA; [|discriminate success].
    destruct (expose_sort (sq w) (sq inj) normalize head inferredA) as [[A [sA hpA]]|] eqn:sortedA;
      [|discriminate success].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)); [|discriminate success].
    match type of success with context [search fuel ?Γ ?hw rawB] =>
      destruct (search fuel Γ hw rawB) as [inferredB|] eqn:foundB; [|discriminate success]
    end.
    destruct (expose_sort (sq w) (sq inj) normalize head inferredB) as [[B [sB hpB]]|] eqn:sortedB;
      [|discriminate success].
    pose proof (sameA := expose_sort_retains_subject w inj normalize head inferredA
      (existT _ A (existT _ sA hpA)) sortedA).
    pose proof (sameB := expose_sort_retains_subject w inj normalize head inferredB
      (existT _ B (existT _ sB hpB)) sortedB).
    injection success as same. subst result. cbn in sameA, sameB |- *.
    now rw sameA sameB (ih _ _ _ _ foundA hA) (ih _ _ _ _ foundB hB).
  - move/andP: absent=> [hA hb].
    destruct (search fuel Γ hw rawA) as [inferredA|] eqn:foundA; [|discriminate success].
    destruct (expose_sort (sq w) (sq inj) normalize head inferredA) as [[A [sA hpA]]|] eqn:sortedA;
      [|discriminate success].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)); [|discriminate success].
    match type of success with context [search fuel ?Γ ?hw rawb] =>
      destruct (search fuel Γ hw rawb) as [[b [B hpb]]|] eqn:foundb; [|discriminate success]
    end.
    match type of success with context [computed_assigned_sort ?w ?inj ?norm ?head ?typed] =>
      destruct (computed_assigned_sort w inj norm head typed) as [[sB hB]|]; [|discriminate success]
    end.
    match type of success with context [normalize_cache_products ?w ?inj ?norm ?depth ?head ?Γ ?t ?s ?typed] =>
      destruct (normalize_cache_products w inj norm depth head Γ t s typed) as [B' hB']
    end.
    pose proof (sameA := expose_sort_retains_subject w inj normalize head inferredA
      (existT _ A (existT _ sA hpA)) sortedA).
    injection success as same. subst result. cbn in sameA |- *.
    now rw sameA (ih _ _ _ _ foundA hA) (ih _ _ _ _ foundb hb).
  - move/andP: absent=> [/andP [hb hA] hbody].
    destruct (search fuel Γ hw rawA) as [inferredA|] eqn:foundA; [|discriminate success].
    destruct (expose_sort (sq w) (sq inj) normalize head inferredA) as [[A [sA hpA]]|] eqn:sortedA;
      [|discriminate success].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)); [|discriminate success].
    destruct (search fuel Γ hw rawb) as [inferredb|] eqn:foundb; [|discriminate success].
    match type of success with context [check_inferred _ _ _ _ _ _ _ ?sorted ?inferred] =>
      destruct (check_inferred (sq w) (sq inj) (sq norm) (sq comparison)
        normalize budget head sorted inferred) as [[b hpb]|] eqn:checked;
      [pose proof (sameb := check_inferred_retains_subject w inj norm comparison normalize budget head
        sorted inferred (existT _ b hpb) checked)|]
    end; [|discriminate success].
    match type of success with context [search fuel ?Γ ?hw rawbody] =>
      destruct (search fuel Γ hw rawbody) as [[body [B hpbody]]|] eqn:foundBody;
        [|discriminate success]
    end.
    match type of success with context [computed_assigned_sort ?w ?inj ?norm ?head ?typed] =>
      destruct (computed_assigned_sort w inj norm head typed) as [[sB hB]|]; [|discriminate success]
    end.
    match type of success with context [normalize_cache_products ?w ?inj ?norm ?depth ?head ?Γ ?t ?s ?typed] =>
      destruct (normalize_cache_products w inj norm depth head Γ t s typed) as [B' hB']
    end.
    pose proof (sameA := expose_sort_retains_subject w inj normalize head inferredA
      (existT _ A (existT _ sA hpA)) sortedA).
    injection success as same. subst result. cbn in sameA, sameb |- *.
    now rw sameA sameb (ih _ _ _ _ foundA hA) (ih _ _ _ _ foundb hb) (ih _ _ _ _ foundBody hbody).
  - exact (application_search_absent w inj norm comparison normalize budget head (search fuel)
      kn Γ hw rawf rawargs result ih absent success).
  - destruct (from_some_result _ _ result success) as [d [lookup accepted]].
    destruct (instance_dec (Σ := Σ) d.(cst_universes) u); [|discriminate accepted].
    injection accepted as same. subst result. reflexivity.
  - destruct (infer_saturated_application (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head (search fuel) Γ hw (Ast.tInd ind u) []) as [saturated|] eqn:found.
    + injection success as same. subst result.
      exact (saturated_application_absent w inj norm comparison normalize budget head (search fuel)
        kn Γ hw (Ast.tInd ind u) [] saturated ih absent found).
    + eapply inductive_eta_absent; [|exact absent|exact success].
      intros md id declared. exact (ind_fields ind md id u declared absent).
  - destruct (infer_saturated_application (sq w) (sq inj) (sq norm) (sq comparison)
      normalize budget head (search fuel) Γ hw (Ast.tConstruct ind k u) []) as [saturated|] eqn:found.
    + injection success as same. subst result.
      exact (saturated_application_absent w inj norm comparison normalize budget head (search fuel)
        kn Γ hw (Ast.tConstruct ind k u) [] saturated ih absent found).
    + eapply constructor_eta_absent; [|exact absent|exact success].
      intros md id cd declared. exact (cstr_fields ind k md id cd u declared absent).
  - exact (case_search_absent w inj norm comparison normalize budget head (search fuel)
      kn Γ hw ci rawp rawc rawbrs result ih absent success).
  - exact (projection_search_absent w inj norm comparison normalize budget head (search fuel)
      kn Γ hw p rawc result ih absent success).
  - exact (recursive_search_absent w inj norm comparison normalize budget head (search fuel)
      kn guard Γ hw Fix ds n result ih absent success).
  - exact (recursive_search_absent w inj norm comparison normalize budget head (search fuel)
      kn guard Γ hw CoFix ds n result ih absent success).
Qed.
End InferenceOccurrences.

(** The block being reconstructed is present only as an arity declaration.
    All other global telescopes come from the fresh, checked prefix. *)
Theorem inferred_arity_extension_absent {cf : checker_flags} (Σ : global_env_ext)
    kn block (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (world : ∥ wf (arities_env Σ kn block) ∥)
    (inj : ∥ Property1 (arities_env Σ kn block) ∥)
    (norm : ∥ TypingCertificates.DeepNormalizationIn (arities_env Σ kn block) ∥)
    (comparison : ∥ DeclarativeComparisonInjectivity (arities_env Σ kn block) ∥)
    (normalize : annotation_normalization_function (Σ := arities_env Σ kn block)) budget head
    (guards : forall kind Γ ds, {guard kind (arities_env Σ kn block) Γ ds} +
      {~ guard kind (arities_env Σ kn block) Γ ds})
    fuel Γ hw raw result
    (success : infer_template world inj norm comparison normalize budget head guards
      fuel Γ hw raw = Some result)
    (absent : template_no_ind_occ kn raw) : no_ind_occ kn result.π1.
Proof.
  destruct world as [w]. destruct inj as [inj]. destruct norm as [norm].
  destruct comparison as [comparison].
  exact (inference_preserves_absence w inj norm comparison normalize budget head guards
    kn (arities_recovery_telescopes_absent Σ kn block prefix_wf fresh) fuel
    Γ hw raw result success absent).
Qed.

Theorem inferred_arity_extension_no_block_occ {cf : checker_flags} (Σ : global_env_ext)
    kn block (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (world : ∥ wf (arities_env Σ kn block) ∥)
    (inj : ∥ Property1 (arities_env Σ kn block) ∥)
    (norm : ∥ TypingCertificates.DeepNormalizationIn (arities_env Σ kn block) ∥)
    (comparison : ∥ DeclarativeComparisonInjectivity (arities_env Σ kn block) ∥)
    (normalize : annotation_normalization_function (Σ := arities_env Σ kn block)) budget head
    (guards : forall kind Γ ds, {guard kind (arities_env Σ kn block) Γ ds} +
      {~ guard kind (arities_env Σ kn block) Γ ds})
    fuel Γ hw raw result
    (success : infer_template world inj norm comparison normalize budget head guards
      fuel Γ hw raw = Some result)
    (absent : template_no_ind_occ kn raw) : no_block_occ kn Γ result.π1.
Proof.
  unfold no_block_occ. apply/andP; split.
  - pose proof (typed := map_squash fst result.π2.π2).
    destruct typed as [typed]. destruct world as [world].
    exact (subject_closed (wfΣ := world) typed).
  - exact (inferred_arity_extension_absent Σ kn block prefix_wf fresh world inj norm comparison
      normalize budget head guards fuel Γ hw raw result success absent).
Qed.

(** This positivity certificate follows the executable inference result;
    it requires neither equal erasures nor equal reconstructed annotations. *)
Corollary inferred_nonrecursive_argument_positive {cf : checker_flags} (Σ : global_env_ext)
    kn block target (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
    (world : ∥ wf (arities_env Σ kn block) ∥)
    (inj : ∥ Property1 (arities_env Σ kn block) ∥)
    (norm : ∥ TypingCertificates.DeepNormalizationIn (arities_env Σ kn block) ∥)
    (comparison : ∥ DeclarativeComparisonInjectivity (arities_env Σ kn block) ∥)
    (normalize : annotation_normalization_function (Σ := arities_env Σ kn block)) budget head
    (guards : forall kind Γ ds, {guard kind (arities_env Σ kn block) Γ ds} +
      {~ guard kind (arities_env Σ kn block) Γ ds})
    fuel Γ hw raw result
    (success : infer_template world inj norm comparison normalize budget head guards
      fuel Γ hw raw = Some result)
    (absent : template_no_ind_occ kn raw) : positive_cstr_arg kn target Γ result.π1.
Proof.
  apply pos_arg_closed.
  exact (inferred_arity_extension_no_block_occ Σ kn block prefix_wf fresh world inj norm comparison
    normalize budget head guards fuel Γ hw raw result success absent).
Qed.
